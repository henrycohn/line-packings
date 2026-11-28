module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_10_gram567_run : box17503_10_gram539_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram539_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram539_right

private def box17503_10_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram539_right 0 0 1 8 (53122524400617) false).map Grid.toRows)
private def box17503_10_gram567_left : Option (Grid 11) := box17503_10_gram567_leftRows.map Grid.ofRows
private theorem box17503_10_gram567_left_eq : splitChild? row17503Orientation.signs box17503_10_gram539_right 0 0 1 8 (53122524400617) false = box17503_10_gram567_left := by decide +kernel

private def box17503_10_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram539_right 0 0 1 8 (53122524400617) true).map Grid.toRows)
private def box17503_10_gram567_right : Option (Grid 11) := box17503_10_gram567_rightRows.map Grid.ofRows
private theorem box17503_10_gram567_right_eq : splitChild? row17503Orientation.signs box17503_10_gram539_right 0 0 1 8 (53122524400617) true = box17503_10_gram567_right := by decide +kernel

private def box17503_10_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram567_left.bind (run row17503Orientation.signs 2 0x70818731))).map Grid.toRows)
private def box17503_10_gram568_run0 : Option (Grid 11) := box17503_10_gram568_run0Rows.map Grid.ofRows
private theorem box17503_10_gram568_run0_eq : (box17503_10_gram567_left.bind (run row17503Orientation.signs 2 0x70818731)) = box17503_10_gram568_run0 := by decide +kernel

private theorem box17503_10_gram568_run : box17503_10_gram567_left.bind (run row17503Orientation.signs 2 0x70818731) = box17503_10_gram568_run0 :=
  box17503_10_gram568_run0_eq

private def box17503_10_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram568_run0 0 0 8 10 (-123794306852361) false).map Grid.toRows)
private def box17503_10_gram568_left : Option (Grid 11) := box17503_10_gram568_leftRows.map Grid.ofRows
private theorem box17503_10_gram568_left_eq : splitChild? row17503Orientation.signs box17503_10_gram568_run0 0 0 8 10 (-123794306852361) false = box17503_10_gram568_left := by decide +kernel

private def box17503_10_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram568_run0 0 0 8 10 (-123794306852361) true).map Grid.toRows)
private def box17503_10_gram568_right : Option (Grid 11) := box17503_10_gram568_rightRows.map Grid.ofRows
private theorem box17503_10_gram568_right_eq : splitChild? row17503Orientation.signs box17503_10_gram568_run0 0 0 8 10 (-123794306852361) true = box17503_10_gram568_right := by decide +kernel

private def box17503_10_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram568_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_10_gram569_run0 : Option (Grid 11) := box17503_10_gram569_run0Rows.map Grid.ofRows
private theorem box17503_10_gram569_run0_eq : (box17503_10_gram568_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_10_gram569_run0 := by decide +kernel

private theorem box17503_10_gram569_run : box17503_10_gram568_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_10_gram569_run0 :=
  box17503_10_gram569_run0_eq

private def box17503_10_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram569_run0 0 0 1 10 (123794306852360) false).map Grid.toRows)
private def box17503_10_gram569_left : Option (Grid 11) := box17503_10_gram569_leftRows.map Grid.ofRows
private theorem box17503_10_gram569_left_eq : splitChild? row17503Orientation.signs box17503_10_gram569_run0 0 0 1 10 (123794306852360) false = box17503_10_gram569_left := by decide +kernel

private def box17503_10_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram569_run0 0 0 1 10 (123794306852360) true).map Grid.toRows)
private def box17503_10_gram569_right : Option (Grid 11) := box17503_10_gram569_rightRows.map Grid.ofRows
private theorem box17503_10_gram569_right_eq : splitChild? row17503Orientation.signs box17503_10_gram569_run0 0 0 1 10 (123794306852360) true = box17503_10_gram569_right := by decide +kernel

private def box17503_10_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram569_left.bind (run row17503Orientation.signs 2 0xa18787a1))).map Grid.toRows)
private def box17503_10_gram570_run0 : Option (Grid 11) := box17503_10_gram570_run0Rows.map Grid.ofRows
private theorem box17503_10_gram570_run0_eq : (box17503_10_gram569_left.bind (run row17503Orientation.signs 2 0xa18787a1)) = box17503_10_gram570_run0 := by decide +kernel

private theorem box17503_10_gram570_run : box17503_10_gram569_left.bind (run row17503Orientation.signs 2 0xa18787a1) = box17503_10_gram570_run0 :=
  box17503_10_gram570_run0_eq

def box17503_10_gram570 : Tree 11 := .close 2 0xa18787a1
private theorem box17503_10_gram570_checked : box17503_10_gram570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram569_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram570_run (by decide +kernel)

private def box17503_10_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram569_right.bind (run row17503Orientation.signs 8 0x4031431040314310403143104031431040314381867191a461a484a1a071a041))).map Grid.toRows)
private def box17503_10_gram571_run0 : Option (Grid 11) := box17503_10_gram571_run0Rows.map Grid.ofRows
private theorem box17503_10_gram571_run0_eq : (box17503_10_gram569_right.bind (run row17503Orientation.signs 8 0x4031431040314310403143104031431040314381867191a461a484a1a071a041)) = box17503_10_gram571_run0 := by decide +kernel

private def box17503_10_gram571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram571_run0.bind (run row17503Orientation.signs 8 0x40314310403143104031431040314310))).map Grid.toRows)
private def box17503_10_gram571_run8 : Option (Grid 11) := box17503_10_gram571_run8Rows.map Grid.ofRows
private theorem box17503_10_gram571_run8_eq : (box17503_10_gram571_run0.bind (run row17503Orientation.signs 8 0x40314310403143104031431040314310)) = box17503_10_gram571_run8 := by decide +kernel

private theorem box17503_10_gram571_run : box17503_10_gram569_right.bind (run row17503Orientation.signs 16 0x4031431040314310403143104031431040314381867191a461a484a1a071a041) = box17503_10_gram571_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x4031431040314310403143104031431040314381867191a461a484a1a071a041 box17503_10_gram571_run0_eq (box17503_10_gram571_run8_eq)

private def box17503_10_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram571_run8 0 0 1 8 (28818570191337) false).map Grid.toRows)
private def box17503_10_gram571_left : Option (Grid 11) := box17503_10_gram571_leftRows.map Grid.ofRows
private theorem box17503_10_gram571_left_eq : splitChild? row17503Orientation.signs box17503_10_gram571_run8 0 0 1 8 (28818570191337) false = box17503_10_gram571_left := by decide +kernel

private def box17503_10_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram571_run8 0 0 1 8 (28818570191337) true).map Grid.toRows)
private def box17503_10_gram571_right : Option (Grid 11) := box17503_10_gram571_rightRows.map Grid.ofRows
private theorem box17503_10_gram571_right_eq : splitChild? row17503Orientation.signs box17503_10_gram571_run8 0 0 1 8 (28818570191337) true = box17503_10_gram571_right := by decide +kernel

private def box17503_10_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram571_left.bind (run row17503Orientation.signs 4 0x81a787a1a8718731))).map Grid.toRows)
private def box17503_10_gram572_run0 : Option (Grid 11) := box17503_10_gram572_run0Rows.map Grid.ofRows
private theorem box17503_10_gram572_run0_eq : (box17503_10_gram571_left.bind (run row17503Orientation.signs 4 0x81a787a1a8718731)) = box17503_10_gram572_run0 := by decide +kernel

private theorem box17503_10_gram572_run : box17503_10_gram571_left.bind (run row17503Orientation.signs 4 0x81a787a1a8718731) = box17503_10_gram572_run0 :=
  box17503_10_gram572_run0_eq

def box17503_10_gram572 : Tree 11 := .close 4 0x81a787a1a8718731
private theorem box17503_10_gram572_checked : box17503_10_gram572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram571_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram572_run (by decide +kernel)

private def box17503_10_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram571_right.bind (run row17503Orientation.signs 8 0xa940a920a28590849062605292a182a1a2814081804184a082a0a9802180a25050a8608450a2a081908140819041843180314310))).map Grid.toRows)
private def box17503_10_gram573_run0 : Option (Grid 11) := box17503_10_gram573_run0Rows.map Grid.ofRows
private theorem box17503_10_gram573_run0_eq : (box17503_10_gram571_right.bind (run row17503Orientation.signs 8 0xa940a920a28590849062605292a182a1a2814081804184a082a0a9802180a25050a8608450a2a081908140819041843180314310)) = box17503_10_gram573_run0 := by decide +kernel

private def box17503_10_gram573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram573_run0.bind (run row17503Orientation.signs 8 0xa940a920a28590849062605292a182a1a2814081804184a082a0a9802180a25050a86084))).map Grid.toRows)
private def box17503_10_gram573_run8 : Option (Grid 11) := box17503_10_gram573_run8Rows.map Grid.ofRows
private theorem box17503_10_gram573_run8_eq : (box17503_10_gram573_run0.bind (run row17503Orientation.signs 8 0xa940a920a28590849062605292a182a1a2814081804184a082a0a9802180a25050a86084)) = box17503_10_gram573_run8 := by decide +kernel

private def box17503_10_gram573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram573_run8.bind (run row17503Orientation.signs 8 0xa940a920a28590849062605292a182a1a2814081))).map Grid.toRows)
private def box17503_10_gram573_run16 : Option (Grid 11) := box17503_10_gram573_run16Rows.map Grid.ofRows
private theorem box17503_10_gram573_run16_eq : (box17503_10_gram573_run8.bind (run row17503Orientation.signs 8 0xa940a920a28590849062605292a182a1a2814081)) = box17503_10_gram573_run16 := by decide +kernel

private def box17503_10_gram573_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram573_run16.bind (run row17503Orientation.signs 2 0xa940a920))).map Grid.toRows)
private def box17503_10_gram573_run24 : Option (Grid 11) := box17503_10_gram573_run24Rows.map Grid.ofRows
private theorem box17503_10_gram573_run24_eq : (box17503_10_gram573_run16.bind (run row17503Orientation.signs 2 0xa940a920)) = box17503_10_gram573_run24 := by decide +kernel

private theorem box17503_10_gram573_run : box17503_10_gram571_right.bind (run row17503Orientation.signs 26 0xa940a920a28590849062605292a182a1a2814081804184a082a0a9802180a25050a8608450a2a081908140819041843180314310) = box17503_10_gram573_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa940a920a28590849062605292a182a1a2814081804184a082a0a9802180a25050a8608450a2a081908140819041843180314310 box17503_10_gram573_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa940a920a28590849062605292a182a1a2814081804184a082a0a9802180a25050a86084 box17503_10_gram573_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa940a920a28590849062605292a182a1a2814081 box17503_10_gram573_run16_eq (box17503_10_gram573_run24_eq)))

def box17503_10_gram573 : Tree 11 := .close 26 0xa940a920a28590849062605292a182a1a2814081804184a082a0a9802180a25050a8608450a2a081908140819041843180314310
private theorem box17503_10_gram573_checked : box17503_10_gram573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram571_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram573_run (by decide +kernel)

def box17503_10_gram571 : Tree 11 := .split 16 0x4031431040314310403143104031431040314381867191a461a484a1a071a041 1 8 (28818570191337) box17503_10_gram572 box17503_10_gram573
private theorem box17503_10_gram571_checked : box17503_10_gram571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram569_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram571_run box17503_10_gram571_left_eq box17503_10_gram571_right_eq box17503_10_gram572_checked box17503_10_gram573_checked

def box17503_10_gram569 : Tree 11 := .split 2 0x82a5a285 1 10 (123794306852360) box17503_10_gram570 box17503_10_gram571
private theorem box17503_10_gram569_checked : box17503_10_gram569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram568_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram569_run box17503_10_gram569_left_eq box17503_10_gram569_right_eq box17503_10_gram570_checked box17503_10_gram571_checked

private theorem box17503_10_gram574_run : box17503_10_gram568_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram568_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram568_right

private def box17503_10_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram568_right 0 0 1 10 (123794306852360) false).map Grid.toRows)
private def box17503_10_gram574_left : Option (Grid 11) := box17503_10_gram574_leftRows.map Grid.ofRows
private theorem box17503_10_gram574_left_eq : splitChild? row17503Orientation.signs box17503_10_gram568_right 0 0 1 10 (123794306852360) false = box17503_10_gram574_left := by decide +kernel

private def box17503_10_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram568_right 0 0 1 10 (123794306852360) true).map Grid.toRows)
private def box17503_10_gram574_right : Option (Grid 11) := box17503_10_gram574_rightRows.map Grid.ofRows
private theorem box17503_10_gram574_right_eq : splitChild? row17503Orientation.signs box17503_10_gram568_right 0 0 1 10 (123794306852360) true = box17503_10_gram574_right := by decide +kernel

private def box17503_10_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram574_left.bind (run row17503Orientation.signs 3 0xa18787a1a871))).map Grid.toRows)
private def box17503_10_gram575_run0 : Option (Grid 11) := box17503_10_gram575_run0Rows.map Grid.ofRows
private theorem box17503_10_gram575_run0_eq : (box17503_10_gram574_left.bind (run row17503Orientation.signs 3 0xa18787a1a871)) = box17503_10_gram575_run0 := by decide +kernel

private theorem box17503_10_gram575_run : box17503_10_gram574_left.bind (run row17503Orientation.signs 3 0xa18787a1a871) = box17503_10_gram575_run0 :=
  box17503_10_gram575_run0_eq

def box17503_10_gram575 : Tree 11 := .close 3 0xa18787a1a871
private theorem box17503_10_gram575_checked : box17503_10_gram575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram574_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram575_run (by decide +kernel)

private def box17503_10_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram574_right.bind (run row17503Orientation.signs 8 0x8041403184a0431043814081804184a081a040a1a081a071a041))).map Grid.toRows)
private def box17503_10_gram576_run0 : Option (Grid 11) := box17503_10_gram576_run0Rows.map Grid.ofRows
private theorem box17503_10_gram576_run0_eq : (box17503_10_gram574_right.bind (run row17503Orientation.signs 8 0x8041403184a0431043814081804184a081a040a1a081a071a041)) = box17503_10_gram576_run0 := by decide +kernel

private def box17503_10_gram576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram576_run0.bind (run row17503Orientation.signs 5 0x8041403184a043104381))).map Grid.toRows)
private def box17503_10_gram576_run8 : Option (Grid 11) := box17503_10_gram576_run8Rows.map Grid.ofRows
private theorem box17503_10_gram576_run8_eq : (box17503_10_gram576_run0.bind (run row17503Orientation.signs 5 0x8041403184a043104381)) = box17503_10_gram576_run8 := by decide +kernel

private theorem box17503_10_gram576_run : box17503_10_gram574_right.bind (run row17503Orientation.signs 13 0x8041403184a0431043814081804184a081a040a1a081a071a041) = box17503_10_gram576_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8041403184a0431043814081804184a081a040a1a081a071a041 box17503_10_gram576_run0_eq (box17503_10_gram576_run8_eq)

def box17503_10_gram576 : Tree 11 := .close 13 0x8041403184a0431043814081804184a081a040a1a081a071a041
private theorem box17503_10_gram576_checked : box17503_10_gram576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram574_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram576_run (by decide +kernel)

def box17503_10_gram574 : Tree 11 := .split 0 0x0 1 10 (123794306852360) box17503_10_gram575 box17503_10_gram576
private theorem box17503_10_gram574_checked : box17503_10_gram574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram568_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram574_run box17503_10_gram574_left_eq box17503_10_gram574_right_eq box17503_10_gram575_checked box17503_10_gram576_checked

def box17503_10_gram568 : Tree 11 := .split 2 0x70818731 8 10 (-123794306852361) box17503_10_gram569 box17503_10_gram574
private theorem box17503_10_gram568_checked : box17503_10_gram568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram567_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram568_run box17503_10_gram568_left_eq box17503_10_gram568_right_eq box17503_10_gram569_checked box17503_10_gram574_checked

private def box17503_10_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram567_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram577_run0 : Option (Grid 11) := box17503_10_gram577_run0Rows.map Grid.ofRows
private theorem box17503_10_gram577_run0_eq : (box17503_10_gram567_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram577_run0 := by decide +kernel

private theorem box17503_10_gram577_run : box17503_10_gram567_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram577_run0 :=
  box17503_10_gram577_run0_eq

private def box17503_10_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram577_run0 0 0 8 10 (-123794306852361) false).map Grid.toRows)
private def box17503_10_gram577_left : Option (Grid 11) := box17503_10_gram577_leftRows.map Grid.ofRows
private theorem box17503_10_gram577_left_eq : splitChild? row17503Orientation.signs box17503_10_gram577_run0 0 0 8 10 (-123794306852361) false = box17503_10_gram577_left := by decide +kernel

private def box17503_10_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram577_run0 0 0 8 10 (-123794306852361) true).map Grid.toRows)
private def box17503_10_gram577_right : Option (Grid 11) := box17503_10_gram577_rightRows.map Grid.ofRows
private theorem box17503_10_gram577_right_eq : splitChild? row17503Orientation.signs box17503_10_gram577_run0 0 0 8 10 (-123794306852361) true = box17503_10_gram577_right := by decide +kernel

private def box17503_10_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram577_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_10_gram578_run0 : Option (Grid 11) := box17503_10_gram578_run0Rows.map Grid.ofRows
private theorem box17503_10_gram578_run0_eq : (box17503_10_gram577_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_10_gram578_run0 := by decide +kernel

private theorem box17503_10_gram578_run : box17503_10_gram577_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_10_gram578_run0 :=
  box17503_10_gram578_run0_eq

private def box17503_10_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram578_run0 0 0 1 10 (123794306852360) false).map Grid.toRows)
private def box17503_10_gram578_left : Option (Grid 11) := box17503_10_gram578_leftRows.map Grid.ofRows
private theorem box17503_10_gram578_left_eq : splitChild? row17503Orientation.signs box17503_10_gram578_run0 0 0 1 10 (123794306852360) false = box17503_10_gram578_left := by decide +kernel

private def box17503_10_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram578_run0 0 0 1 10 (123794306852360) true).map Grid.toRows)
private def box17503_10_gram578_right : Option (Grid 11) := box17503_10_gram578_rightRows.map Grid.ofRows
private theorem box17503_10_gram578_right_eq : splitChild? row17503Orientation.signs box17503_10_gram578_run0 0 0 1 10 (123794306852360) true = box17503_10_gram578_right := by decide +kernel

private def box17503_10_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram578_left.bind (run row17503Orientation.signs 4 0xa081a041408184a1))).map Grid.toRows)
private def box17503_10_gram579_run0 : Option (Grid 11) := box17503_10_gram579_run0Rows.map Grid.ofRows
private theorem box17503_10_gram579_run0_eq : (box17503_10_gram578_left.bind (run row17503Orientation.signs 4 0xa081a041408184a1)) = box17503_10_gram579_run0 := by decide +kernel

private theorem box17503_10_gram579_run : box17503_10_gram578_left.bind (run row17503Orientation.signs 4 0xa081a041408184a1) = box17503_10_gram579_run0 :=
  box17503_10_gram579_run0_eq

private def box17503_10_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram579_run0 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram579_left : Option (Grid 11) := box17503_10_gram579_leftRows.map Grid.ofRows
private theorem box17503_10_gram579_left_eq : splitChild? row17503Orientation.signs box17503_10_gram579_run0 0 0 1 8 (77426478609897) false = box17503_10_gram579_left := by decide +kernel

private def box17503_10_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram579_run0 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram579_right : Option (Grid 11) := box17503_10_gram579_rightRows.map Grid.ofRows
private theorem box17503_10_gram579_right_eq : splitChild? row17503Orientation.signs box17503_10_gram579_run0 0 0 1 8 (77426478609897) true = box17503_10_gram579_right := by decide +kernel

private def box17503_10_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram579_left.bind (run row17503Orientation.signs 8 0x80949082906260329281923182a02180321021a8a2859384918482a1438184a02180a0814081803184a0))).map Grid.toRows)
private def box17503_10_gram580_run0 : Option (Grid 11) := box17503_10_gram580_run0Rows.map Grid.ofRows
private theorem box17503_10_gram580_run0_eq : (box17503_10_gram579_left.bind (run row17503Orientation.signs 8 0x80949082906260329281923182a02180321021a8a2859384918482a1438184a02180a0814081803184a0)) = box17503_10_gram580_run0 := by decide +kernel

private def box17503_10_gram580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram580_run0.bind (run row17503Orientation.signs 8 0x80949082906260329281923182a02180321021a8a28593849184))).map Grid.toRows)
private def box17503_10_gram580_run8 : Option (Grid 11) := box17503_10_gram580_run8Rows.map Grid.ofRows
private theorem box17503_10_gram580_run8_eq : (box17503_10_gram580_run0.bind (run row17503Orientation.signs 8 0x80949082906260329281923182a02180321021a8a28593849184)) = box17503_10_gram580_run8 := by decide +kernel

private def box17503_10_gram580_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram580_run8.bind (run row17503Orientation.signs 5 0x80949082906260329281))).map Grid.toRows)
private def box17503_10_gram580_run16 : Option (Grid 11) := box17503_10_gram580_run16Rows.map Grid.ofRows
private theorem box17503_10_gram580_run16_eq : (box17503_10_gram580_run8.bind (run row17503Orientation.signs 5 0x80949082906260329281)) = box17503_10_gram580_run16 := by decide +kernel

private theorem box17503_10_gram580_run : box17503_10_gram579_left.bind (run row17503Orientation.signs 21 0x80949082906260329281923182a02180321021a8a2859384918482a1438184a02180a0814081803184a0) = box17503_10_gram580_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x80949082906260329281923182a02180321021a8a2859384918482a1438184a02180a0814081803184a0 box17503_10_gram580_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x80949082906260329281923182a02180321021a8a28593849184 box17503_10_gram580_run8_eq (box17503_10_gram580_run16_eq))

def box17503_10_gram580 : Tree 11 := .close 21 0x80949082906260329281923182a02180321021a8a2859384918482a1438184a02180a0814081803184a0
private theorem box17503_10_gram580_checked : box17503_10_gram580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram579_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram580_run (by decide +kernel)

private def box17503_10_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram579_right.bind (run row17503Orientation.signs 7 0x9041918484a0a0814081803184a0))).map Grid.toRows)
private def box17503_10_gram581_run0 : Option (Grid 11) := box17503_10_gram581_run0Rows.map Grid.ofRows
private theorem box17503_10_gram581_run0_eq : (box17503_10_gram579_right.bind (run row17503Orientation.signs 7 0x9041918484a0a0814081803184a0)) = box17503_10_gram581_run0 := by decide +kernel

private theorem box17503_10_gram581_run : box17503_10_gram579_right.bind (run row17503Orientation.signs 7 0x9041918484a0a0814081803184a0) = box17503_10_gram581_run0 :=
  box17503_10_gram581_run0_eq

private def box17503_10_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram581_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram581_left : Option (Grid 11) := box17503_10_gram581_leftRows.map Grid.ofRows
private theorem box17503_10_gram581_left_eq : splitChild? row17503Orientation.signs box17503_10_gram581_run0 0 0 1 10 (111268983051703) false = box17503_10_gram581_left := by decide +kernel

private def box17503_10_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram581_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram581_right : Option (Grid 11) := box17503_10_gram581_rightRows.map Grid.ofRows
private theorem box17503_10_gram581_right_eq : splitChild? row17503Orientation.signs box17503_10_gram581_run0 0 0 1 10 (111268983051703) true = box17503_10_gram581_right := by decide +kernel

private def box17503_10_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram581_left.bind (run row17503Orientation.signs 8 0x408184a0a087873170317183708387a1a081))).map Grid.toRows)
private def box17503_10_gram582_run0 : Option (Grid 11) := box17503_10_gram582_run0Rows.map Grid.ofRows
private theorem box17503_10_gram582_run0_eq : (box17503_10_gram581_left.bind (run row17503Orientation.signs 8 0x408184a0a087873170317183708387a1a081)) = box17503_10_gram582_run0 := by decide +kernel

private def box17503_10_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram582_run0.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_10_gram582_run8 : Option (Grid 11) := box17503_10_gram582_run8Rows.map Grid.ofRows
private theorem box17503_10_gram582_run8_eq : (box17503_10_gram582_run0.bind (run row17503Orientation.signs 1 0x4081)) = box17503_10_gram582_run8 := by decide +kernel

private theorem box17503_10_gram582_run : box17503_10_gram581_left.bind (run row17503Orientation.signs 9 0x408184a0a087873170317183708387a1a081) = box17503_10_gram582_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x408184a0a087873170317183708387a1a081 box17503_10_gram582_run0_eq (box17503_10_gram582_run8_eq)

private def box17503_10_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram582_run8 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram582_left : Option (Grid 11) := box17503_10_gram582_leftRows.map Grid.ofRows
private theorem box17503_10_gram582_left_eq : splitChild? row17503Orientation.signs box17503_10_gram582_run8 0 0 8 10 (-136319630653018) false = box17503_10_gram582_left := by decide +kernel

private def box17503_10_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram582_run8 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram582_right : Option (Grid 11) := box17503_10_gram582_rightRows.map Grid.ofRows
private theorem box17503_10_gram582_right_eq : splitChild? row17503Orientation.signs box17503_10_gram582_run8 0 0 8 10 (-136319630653018) true = box17503_10_gram582_right := by decide +kernel

private def box17503_10_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram582_left.bind (run row17503Orientation.signs 8 0xa092a08292a182a1a981a2818271a251218051a882a591849084408184a0))).map Grid.toRows)
private def box17503_10_gram583_run0 : Option (Grid 11) := box17503_10_gram583_run0Rows.map Grid.ofRows
private theorem box17503_10_gram583_run0_eq : (box17503_10_gram582_left.bind (run row17503Orientation.signs 8 0xa092a08292a182a1a981a2818271a251218051a882a591849084408184a0)) = box17503_10_gram583_run0 := by decide +kernel

private def box17503_10_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram583_run0.bind (run row17503Orientation.signs 7 0xa092a08292a182a1a981a2818271))).map Grid.toRows)
private def box17503_10_gram583_run8 : Option (Grid 11) := box17503_10_gram583_run8Rows.map Grid.ofRows
private theorem box17503_10_gram583_run8_eq : (box17503_10_gram583_run0.bind (run row17503Orientation.signs 7 0xa092a08292a182a1a981a2818271)) = box17503_10_gram583_run8 := by decide +kernel

private theorem box17503_10_gram583_run : box17503_10_gram582_left.bind (run row17503Orientation.signs 15 0xa092a08292a182a1a981a2818271a251218051a882a591849084408184a0) = box17503_10_gram583_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa092a08292a182a1a981a2818271a251218051a882a591849084408184a0 box17503_10_gram583_run0_eq (box17503_10_gram583_run8_eq)

def box17503_10_gram583 : Tree 11 := .close 15 0xa092a08292a182a1a981a2818271a251218051a882a591849084408184a0
private theorem box17503_10_gram583_checked : box17503_10_gram583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram582_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram583_run (by decide +kernel)

private def box17503_10_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram582_right.bind (run row17503Orientation.signs 8 0x905292a1a28182a0a98095802180a250215051a850a8a0879184908450a287a1a081408184a0))).map Grid.toRows)
private def box17503_10_gram584_run0 : Option (Grid 11) := box17503_10_gram584_run0Rows.map Grid.ofRows
private theorem box17503_10_gram584_run0_eq : (box17503_10_gram582_right.bind (run row17503Orientation.signs 8 0x905292a1a28182a0a98095802180a250215051a850a8a0879184908450a287a1a081408184a0)) = box17503_10_gram584_run0 := by decide +kernel

private def box17503_10_gram584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram584_run0.bind (run row17503Orientation.signs 8 0x905292a1a28182a0a98095802180a250215051a850a8))).map Grid.toRows)
private def box17503_10_gram584_run8 : Option (Grid 11) := box17503_10_gram584_run8Rows.map Grid.ofRows
private theorem box17503_10_gram584_run8_eq : (box17503_10_gram584_run0.bind (run row17503Orientation.signs 8 0x905292a1a28182a0a98095802180a250215051a850a8)) = box17503_10_gram584_run8 := by decide +kernel

private def box17503_10_gram584_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram584_run8.bind (run row17503Orientation.signs 3 0x905292a1a281))).map Grid.toRows)
private def box17503_10_gram584_run16 : Option (Grid 11) := box17503_10_gram584_run16Rows.map Grid.ofRows
private theorem box17503_10_gram584_run16_eq : (box17503_10_gram584_run8.bind (run row17503Orientation.signs 3 0x905292a1a281)) = box17503_10_gram584_run16 := by decide +kernel

private theorem box17503_10_gram584_run : box17503_10_gram582_right.bind (run row17503Orientation.signs 19 0x905292a1a28182a0a98095802180a250215051a850a8a0879184908450a287a1a081408184a0) = box17503_10_gram584_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x905292a1a28182a0a98095802180a250215051a850a8a0879184908450a287a1a081408184a0 box17503_10_gram584_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a1a28182a0a98095802180a250215051a850a8 box17503_10_gram584_run8_eq (box17503_10_gram584_run16_eq))

def box17503_10_gram584 : Tree 11 := .close 19 0x905292a1a28182a0a98095802180a250215051a850a8a0879184908450a287a1a081408184a0
private theorem box17503_10_gram584_checked : box17503_10_gram584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram582_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram584_run (by decide +kernel)

def box17503_10_gram582 : Tree 11 := .split 9 0x408184a0a087873170317183708387a1a081 8 10 (-136319630653018) box17503_10_gram583 box17503_10_gram584
private theorem box17503_10_gram582_checked : box17503_10_gram582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram581_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram582_run box17503_10_gram582_left_eq box17503_10_gram582_right_eq box17503_10_gram583_checked box17503_10_gram584_checked

private def box17503_10_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram581_right.bind (run row17503Orientation.signs 4 0x408184a04081a041))).map Grid.toRows)
private def box17503_10_gram585_run0 : Option (Grid 11) := box17503_10_gram585_run0Rows.map Grid.ofRows
private theorem box17503_10_gram585_run0_eq : (box17503_10_gram581_right.bind (run row17503Orientation.signs 4 0x408184a04081a041)) = box17503_10_gram585_run0 := by decide +kernel

private theorem box17503_10_gram585_run : box17503_10_gram581_right.bind (run row17503Orientation.signs 4 0x408184a04081a041) = box17503_10_gram585_run0 :=
  box17503_10_gram585_run0_eq

private def box17503_10_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram585_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram585_left : Option (Grid 11) := box17503_10_gram585_leftRows.map Grid.ofRows
private theorem box17503_10_gram585_left_eq : splitChild? row17503Orientation.signs box17503_10_gram585_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram585_left := by decide +kernel

private def box17503_10_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram585_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram585_right : Option (Grid 11) := box17503_10_gram585_rightRows.map Grid.ofRows
private theorem box17503_10_gram585_right_eq : splitChild? row17503Orientation.signs box17503_10_gram585_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram585_right := by decide +kernel

private def box17503_10_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram585_left.bind (run row17503Orientation.signs 8 0x21a772969276a28582a197819281728182719231218082a59384918487a1438184a0))).map Grid.toRows)
private def box17503_10_gram586_run0 : Option (Grid 11) := box17503_10_gram586_run0Rows.map Grid.ofRows
private theorem box17503_10_gram586_run0_eq : (box17503_10_gram585_left.bind (run row17503Orientation.signs 8 0x21a772969276a28582a197819281728182719231218082a59384918487a1438184a0)) = box17503_10_gram586_run0 := by decide +kernel

private def box17503_10_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram586_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28582a19781928172818271))).map Grid.toRows)
private def box17503_10_gram586_run8 : Option (Grid 11) := box17503_10_gram586_run8Rows.map Grid.ofRows
private theorem box17503_10_gram586_run8_eq : (box17503_10_gram586_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28582a19781928172818271)) = box17503_10_gram586_run8 := by decide +kernel

private def box17503_10_gram586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram586_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_10_gram586_run16 : Option (Grid 11) := box17503_10_gram586_run16Rows.map Grid.ofRows
private theorem box17503_10_gram586_run16_eq : (box17503_10_gram586_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_10_gram586_run16 := by decide +kernel

private theorem box17503_10_gram586_run : box17503_10_gram585_left.bind (run row17503Orientation.signs 17 0x21a772969276a28582a197819281728182719231218082a59384918487a1438184a0) = box17503_10_gram586_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a772969276a28582a197819281728182719231218082a59384918487a1438184a0 box17503_10_gram586_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a772969276a28582a19781928172818271 box17503_10_gram586_run8_eq (box17503_10_gram586_run16_eq))

def box17503_10_gram586 : Tree 11 := .close 17 0x21a772969276a28582a197819281728182719231218082a59384918487a1438184a0
private theorem box17503_10_gram586_checked : box17503_10_gram586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram585_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram586_run (by decide +kernel)

private def box17503_10_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram585_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285a9819781827175a87296918492a1a9819781873184a09184718387a1a381a08184a0))).map Grid.toRows)
private def box17503_10_gram587_run0 : Option (Grid 11) := box17503_10_gram587_run0Rows.map Grid.ofRows
private theorem box17503_10_gram587_run0_eq : (box17503_10_gram585_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285a9819781827175a87296918492a1a9819781873184a09184718387a1a381a08184a0)) = box17503_10_gram587_run0 := by decide +kernel

private def box17503_10_gram587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram587_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285a9819781827175a87296918492a1a9819781))).map Grid.toRows)
private def box17503_10_gram587_run8 : Option (Grid 11) := box17503_10_gram587_run8Rows.map Grid.ofRows
private theorem box17503_10_gram587_run8_eq : (box17503_10_gram587_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285a9819781827175a87296918492a1a9819781)) = box17503_10_gram587_run8 := by decide +kernel

private def box17503_10_gram587_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram587_run8.bind (run row17503Orientation.signs 7 0x312021a932a89276a2857285a981))).map Grid.toRows)
private def box17503_10_gram587_run16 : Option (Grid 11) := box17503_10_gram587_run16Rows.map Grid.ofRows
private theorem box17503_10_gram587_run16_eq : (box17503_10_gram587_run8.bind (run row17503Orientation.signs 7 0x312021a932a89276a2857285a981)) = box17503_10_gram587_run16 := by decide +kernel

private theorem box17503_10_gram587_run : box17503_10_gram585_right.bind (run row17503Orientation.signs 23 0x312021a932a89276a2857285a9819781827175a87296918492a1a9819781873184a09184718387a1a381a08184a0) = box17503_10_gram587_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312021a932a89276a2857285a9819781827175a87296918492a1a9819781873184a09184718387a1a381a08184a0 box17503_10_gram587_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312021a932a89276a2857285a9819781827175a87296918492a1a9819781 box17503_10_gram587_run8_eq (box17503_10_gram587_run16_eq))

def box17503_10_gram587 : Tree 11 := .close 23 0x312021a932a89276a2857285a9819781827175a87296918492a1a9819781873184a09184718387a1a381a08184a0
private theorem box17503_10_gram587_checked : box17503_10_gram587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram585_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram587_run (by decide +kernel)

def box17503_10_gram585 : Tree 11 := .split 4 0x408184a04081a041 8 10 (-136319630653018) box17503_10_gram586 box17503_10_gram587
private theorem box17503_10_gram585_checked : box17503_10_gram585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram581_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram585_run box17503_10_gram585_left_eq box17503_10_gram585_right_eq box17503_10_gram586_checked box17503_10_gram587_checked

def box17503_10_gram581 : Tree 11 := .split 7 0x9041918484a0a0814081803184a0 1 10 (111268983051703) box17503_10_gram582 box17503_10_gram585
private theorem box17503_10_gram581_checked : box17503_10_gram581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram579_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram581_run box17503_10_gram581_left_eq box17503_10_gram581_right_eq box17503_10_gram582_checked box17503_10_gram585_checked

def box17503_10_gram579 : Tree 11 := .split 4 0xa081a041408184a1 1 8 (77426478609897) box17503_10_gram580 box17503_10_gram581
private theorem box17503_10_gram579_checked : box17503_10_gram579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram578_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram579_run box17503_10_gram579_left_eq box17503_10_gram579_right_eq box17503_10_gram580_checked box17503_10_gram581_checked

private def box17503_10_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram578_right.bind (run row17503Orientation.signs 4 0xa041408191a484a1))).map Grid.toRows)
private def box17503_10_gram588_run0 : Option (Grid 11) := box17503_10_gram588_run0Rows.map Grid.ofRows
private theorem box17503_10_gram588_run0_eq : (box17503_10_gram578_right.bind (run row17503Orientation.signs 4 0xa041408191a484a1)) = box17503_10_gram588_run0 := by decide +kernel

private theorem box17503_10_gram588_run : box17503_10_gram578_right.bind (run row17503Orientation.signs 4 0xa041408191a484a1) = box17503_10_gram588_run0 :=
  box17503_10_gram588_run0_eq

private def box17503_10_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram588_run0 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram588_left : Option (Grid 11) := box17503_10_gram588_leftRows.map Grid.ofRows
private theorem box17503_10_gram588_left_eq : splitChild? row17503Orientation.signs box17503_10_gram588_run0 0 0 1 8 (77426478609897) false = box17503_10_gram588_left := by decide +kernel

private def box17503_10_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram588_run0 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram588_right : Option (Grid 11) := box17503_10_gram588_rightRows.map Grid.ofRows
private theorem box17503_10_gram588_right_eq : splitChild? row17503Orientation.signs box17503_10_gram588_run0 0 0 1 8 (77426478609897) true = box17503_10_gram588_right := by decide +kernel

private def box17503_10_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram588_left.bind (run row17503Orientation.signs 8 0xa940a920a2859052928182a09580a28592a49084825484a0a980428042104081904184a0218050a8a08140818031))).map Grid.toRows)
private def box17503_10_gram589_run0 : Option (Grid 11) := box17503_10_gram589_run0Rows.map Grid.ofRows
private theorem box17503_10_gram589_run0_eq : (box17503_10_gram588_left.bind (run row17503Orientation.signs 8 0xa940a920a2859052928182a09580a28592a49084825484a0a980428042104081904184a0218050a8a08140818031)) = box17503_10_gram589_run0 := by decide +kernel

private def box17503_10_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram589_run0.bind (run row17503Orientation.signs 8 0xa940a920a2859052928182a09580a28592a49084825484a0a98042804210))).map Grid.toRows)
private def box17503_10_gram589_run8 : Option (Grid 11) := box17503_10_gram589_run8Rows.map Grid.ofRows
private theorem box17503_10_gram589_run8_eq : (box17503_10_gram589_run0.bind (run row17503Orientation.signs 8 0xa940a920a2859052928182a09580a28592a49084825484a0a98042804210)) = box17503_10_gram589_run8 := by decide +kernel

private def box17503_10_gram589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram589_run8.bind (run row17503Orientation.signs 7 0xa940a920a2859052928182a09580))).map Grid.toRows)
private def box17503_10_gram589_run16 : Option (Grid 11) := box17503_10_gram589_run16Rows.map Grid.ofRows
private theorem box17503_10_gram589_run16_eq : (box17503_10_gram589_run8.bind (run row17503Orientation.signs 7 0xa940a920a2859052928182a09580)) = box17503_10_gram589_run16 := by decide +kernel

private theorem box17503_10_gram589_run : box17503_10_gram588_left.bind (run row17503Orientation.signs 23 0xa940a920a2859052928182a09580a28592a49084825484a0a980428042104081904184a0218050a8a08140818031) = box17503_10_gram589_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa940a920a2859052928182a09580a28592a49084825484a0a980428042104081904184a0218050a8a08140818031 box17503_10_gram589_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa940a920a2859052928182a09580a28592a49084825484a0a98042804210 box17503_10_gram589_run8_eq (box17503_10_gram589_run16_eq))

def box17503_10_gram589 : Tree 11 := .close 23 0xa940a920a2859052928182a09580a28592a49084825484a0a980428042104081904184a0218050a8a08140818031
private theorem box17503_10_gram589_checked : box17503_10_gram589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram588_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram589_run (by decide +kernel)

private def box17503_10_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram588_right.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_10_gram590_run0 : Option (Grid 11) := box17503_10_gram590_run0Rows.map Grid.ofRows
private theorem box17503_10_gram590_run0_eq : (box17503_10_gram588_right.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_10_gram590_run0 := by decide +kernel

private theorem box17503_10_gram590_run : box17503_10_gram588_right.bind (run row17503Orientation.signs 2 0x40818031) = box17503_10_gram590_run0 :=
  box17503_10_gram590_run0_eq

private def box17503_10_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram590_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram590_left : Option (Grid 11) := box17503_10_gram590_leftRows.map Grid.ofRows
private theorem box17503_10_gram590_left_eq : splitChild? row17503Orientation.signs box17503_10_gram590_run0 0 0 1 10 (136319630653016) false = box17503_10_gram590_left := by decide +kernel

private def box17503_10_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram590_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram590_right : Option (Grid 11) := box17503_10_gram590_rightRows.map Grid.ofRows
private theorem box17503_10_gram590_right_eq : splitChild? row17503Orientation.signs box17503_10_gram590_run0 0 0 1 10 (136319630653016) true = box17503_10_gram590_right := by decide +kernel

private def box17503_10_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram590_left.bind (run row17503Orientation.signs 3 0x9041408184a1))).map Grid.toRows)
private def box17503_10_gram591_run0 : Option (Grid 11) := box17503_10_gram591_run0Rows.map Grid.ofRows
private theorem box17503_10_gram591_run0_eq : (box17503_10_gram590_left.bind (run row17503Orientation.signs 3 0x9041408184a1)) = box17503_10_gram591_run0 := by decide +kernel

private theorem box17503_10_gram591_run : box17503_10_gram590_left.bind (run row17503Orientation.signs 3 0x9041408184a1) = box17503_10_gram591_run0 :=
  box17503_10_gram591_run0_eq

private def box17503_10_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram591_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram591_left : Option (Grid 11) := box17503_10_gram591_leftRows.map Grid.ofRows
private theorem box17503_10_gram591_left_eq : splitChild? row17503Orientation.signs box17503_10_gram591_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram591_left := by decide +kernel

private def box17503_10_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram591_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram591_right : Option (Grid 11) := box17503_10_gram591_rightRows.map Grid.ofRows
private theorem box17503_10_gram591_right_eq : splitChild? row17503Orientation.signs box17503_10_gram591_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram591_right := by decide +kernel

private def box17503_10_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram591_left.bind (run row17503Orientation.signs 8 0x809490a2a082905292a19580a280a285908482544281408184a042a0a980218050a882a5a081))).map Grid.toRows)
private def box17503_10_gram592_run0 : Option (Grid 11) := box17503_10_gram592_run0Rows.map Grid.ofRows
private theorem box17503_10_gram592_run0_eq : (box17503_10_gram591_left.bind (run row17503Orientation.signs 8 0x809490a2a082905292a19580a280a285908482544281408184a042a0a980218050a882a5a081)) = box17503_10_gram592_run0 := by decide +kernel

private def box17503_10_gram592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram592_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a19580a280a285908482544281))).map Grid.toRows)
private def box17503_10_gram592_run8 : Option (Grid 11) := box17503_10_gram592_run8Rows.map Grid.ofRows
private theorem box17503_10_gram592_run8_eq : (box17503_10_gram592_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a19580a280a285908482544281)) = box17503_10_gram592_run8 := by decide +kernel

private def box17503_10_gram592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram592_run8.bind (run row17503Orientation.signs 3 0x809490a2a082))).map Grid.toRows)
private def box17503_10_gram592_run16 : Option (Grid 11) := box17503_10_gram592_run16Rows.map Grid.ofRows
private theorem box17503_10_gram592_run16_eq : (box17503_10_gram592_run8.bind (run row17503Orientation.signs 3 0x809490a2a082)) = box17503_10_gram592_run16 := by decide +kernel

private theorem box17503_10_gram592_run : box17503_10_gram591_left.bind (run row17503Orientation.signs 19 0x809490a2a082905292a19580a280a285908482544281408184a042a0a980218050a882a5a081) = box17503_10_gram592_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490a2a082905292a19580a280a285908482544281408184a042a0a980218050a882a5a081 box17503_10_gram592_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2a082905292a19580a280a285908482544281 box17503_10_gram592_run8_eq (box17503_10_gram592_run16_eq))

def box17503_10_gram592 : Tree 11 := .close 19 0x809490a2a082905292a19580a280a285908482544281408184a042a0a980218050a882a5a081
private theorem box17503_10_gram592_checked : box17503_10_gram592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram591_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram592_run (by decide +kernel)

private def box17503_10_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram591_right.bind (run row17503Orientation.signs 8 0x92a1a98195809184908484a087a1408184a050a887a3a381a081))).map Grid.toRows)
private def box17503_10_gram593_run0 : Option (Grid 11) := box17503_10_gram593_run0Rows.map Grid.ofRows
private theorem box17503_10_gram593_run0_eq : (box17503_10_gram591_right.bind (run row17503Orientation.signs 8 0x92a1a98195809184908484a087a1408184a050a887a3a381a081)) = box17503_10_gram593_run0 := by decide +kernel

private def box17503_10_gram593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram593_run0.bind (run row17503Orientation.signs 5 0x92a1a981958091849084))).map Grid.toRows)
private def box17503_10_gram593_run8 : Option (Grid 11) := box17503_10_gram593_run8Rows.map Grid.ofRows
private theorem box17503_10_gram593_run8_eq : (box17503_10_gram593_run0.bind (run row17503Orientation.signs 5 0x92a1a981958091849084)) = box17503_10_gram593_run8 := by decide +kernel

private theorem box17503_10_gram593_run : box17503_10_gram591_right.bind (run row17503Orientation.signs 13 0x92a1a98195809184908484a087a1408184a050a887a3a381a081) = box17503_10_gram593_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x92a1a98195809184908484a087a1408184a050a887a3a381a081 box17503_10_gram593_run0_eq (box17503_10_gram593_run8_eq)

private def box17503_10_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram593_run8 0 0 1 8 (89578455714537) false).map Grid.toRows)
private def box17503_10_gram593_left : Option (Grid 11) := box17503_10_gram593_leftRows.map Grid.ofRows
private theorem box17503_10_gram593_left_eq : splitChild? row17503Orientation.signs box17503_10_gram593_run8 0 0 1 8 (89578455714537) false = box17503_10_gram593_left := by decide +kernel

private def box17503_10_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram593_run8 0 0 1 8 (89578455714537) true).map Grid.toRows)
private def box17503_10_gram593_right : Option (Grid 11) := box17503_10_gram593_rightRows.map Grid.ofRows
private theorem box17503_10_gram593_right_eq : splitChild? row17503Orientation.signs box17503_10_gram593_run8 0 0 1 8 (89578455714537) true = box17503_10_gram593_right := by decide +kernel

private def box17503_10_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram593_left.bind (run row17503Orientation.signs 8 0x21a7218772969276a285718387a182a197819281728182712180))).map Grid.toRows)
private def box17503_10_gram594_run0 : Option (Grid 11) := box17503_10_gram594_run0Rows.map Grid.ofRows
private theorem box17503_10_gram594_run0_eq : (box17503_10_gram593_left.bind (run row17503Orientation.signs 8 0x21a7218772969276a285718387a182a197819281728182712180)) = box17503_10_gram594_run0 := by decide +kernel

private def box17503_10_gram594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram594_run0.bind (run row17503Orientation.signs 5 0x21a7218772969276a285))).map Grid.toRows)
private def box17503_10_gram594_run8 : Option (Grid 11) := box17503_10_gram594_run8Rows.map Grid.ofRows
private theorem box17503_10_gram594_run8_eq : (box17503_10_gram594_run0.bind (run row17503Orientation.signs 5 0x21a7218772969276a285)) = box17503_10_gram594_run8 := by decide +kernel

private theorem box17503_10_gram594_run : box17503_10_gram593_left.bind (run row17503Orientation.signs 13 0x21a7218772969276a285718387a182a197819281728182712180) = box17503_10_gram594_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x21a7218772969276a285718387a182a197819281728182712180 box17503_10_gram594_run0_eq (box17503_10_gram594_run8_eq)

def box17503_10_gram594 : Tree 11 := .close 13 0x21a7218772969276a285718387a182a197819281728182712180
private theorem box17503_10_gram594_checked : box17503_10_gram594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram593_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram594_run (by decide +kernel)

private def box17503_10_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram593_right.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a281a25182a0a980218051a85198a08190818031))).map Grid.toRows)
private def box17503_10_gram595_run0 : Option (Grid 11) := box17503_10_gram595_run0Rows.map Grid.ofRows
private theorem box17503_10_gram595_run0_eq : (box17503_10_gram593_right.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a281a25182a0a980218051a85198a08190818031)) = box17503_10_gram595_run0 := by decide +kernel

private def box17503_10_gram595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram595_run0.bind (run row17503Orientation.signs 7 0x50a2a0925092905292a1a281a251))).map Grid.toRows)
private def box17503_10_gram595_run8 : Option (Grid 11) := box17503_10_gram595_run8Rows.map Grid.ofRows
private theorem box17503_10_gram595_run8_eq : (box17503_10_gram595_run0.bind (run row17503Orientation.signs 7 0x50a2a0925092905292a1a281a251)) = box17503_10_gram595_run8 := by decide +kernel

private theorem box17503_10_gram595_run : box17503_10_gram593_right.bind (run row17503Orientation.signs 15 0x50a2a0925092905292a1a281a25182a0a980218051a85198a08190818031) = box17503_10_gram595_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x50a2a0925092905292a1a281a25182a0a980218051a85198a08190818031 box17503_10_gram595_run0_eq (box17503_10_gram595_run8_eq)

def box17503_10_gram595 : Tree 11 := .close 15 0x50a2a0925092905292a1a281a25182a0a980218051a85198a08190818031
private theorem box17503_10_gram595_checked : box17503_10_gram595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram593_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram595_run (by decide +kernel)

def box17503_10_gram593 : Tree 11 := .split 13 0x92a1a98195809184908484a087a1408184a050a887a3a381a081 1 8 (89578455714537) box17503_10_gram594 box17503_10_gram595
private theorem box17503_10_gram593_checked : box17503_10_gram593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram591_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram593_run box17503_10_gram593_left_eq box17503_10_gram593_right_eq box17503_10_gram594_checked box17503_10_gram595_checked

def box17503_10_gram591 : Tree 11 := .split 3 0x9041408184a1 8 10 (-136319630653018) box17503_10_gram592 box17503_10_gram593
private theorem box17503_10_gram591_checked : box17503_10_gram591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram590_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram591_run box17503_10_gram591_left_eq box17503_10_gram591_right_eq box17503_10_gram592_checked box17503_10_gram593_checked

private def box17503_10_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram590_right.bind (run row17503Orientation.signs 5 0x9081904191a451a4a041))).map Grid.toRows)
private def box17503_10_gram596_run0 : Option (Grid 11) := box17503_10_gram596_run0Rows.map Grid.ofRows
private theorem box17503_10_gram596_run0_eq : (box17503_10_gram590_right.bind (run row17503Orientation.signs 5 0x9081904191a451a4a041)) = box17503_10_gram596_run0 := by decide +kernel

private theorem box17503_10_gram596_run : box17503_10_gram590_right.bind (run row17503Orientation.signs 5 0x9081904191a451a4a041) = box17503_10_gram596_run0 :=
  box17503_10_gram596_run0_eq

private def box17503_10_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram596_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram596_left : Option (Grid 11) := box17503_10_gram596_leftRows.map Grid.ofRows
private theorem box17503_10_gram596_left_eq : splitChild? row17503Orientation.signs box17503_10_gram596_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram596_left := by decide +kernel

private def box17503_10_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram596_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram596_right : Option (Grid 11) := box17503_10_gram596_rightRows.map Grid.ofRows
private theorem box17503_10_gram596_right_eq : splitChild? row17503Orientation.signs box17503_10_gram596_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram596_right := by decide +kernel

private def box17503_10_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram596_left.bind (run row17503Orientation.signs 8 0x864086208420642042966084869292a182a0a980648021806420a28560524281408184a082a042a0218050a882a5a285a081))).map Grid.toRows)
private def box17503_10_gram597_run0 : Option (Grid 11) := box17503_10_gram597_run0Rows.map Grid.ofRows
private theorem box17503_10_gram597_run0_eq : (box17503_10_gram596_left.bind (run row17503Orientation.signs 8 0x864086208420642042966084869292a182a0a980648021806420a28560524281408184a082a042a0218050a882a5a285a081)) = box17503_10_gram597_run0 := by decide +kernel

private def box17503_10_gram597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram597_run0.bind (run row17503Orientation.signs 8 0x864086208420642042966084869292a182a0a980648021806420a285605242814081))).map Grid.toRows)
private def box17503_10_gram597_run8 : Option (Grid 11) := box17503_10_gram597_run8Rows.map Grid.ofRows
private theorem box17503_10_gram597_run8_eq : (box17503_10_gram597_run0.bind (run row17503Orientation.signs 8 0x864086208420642042966084869292a182a0a980648021806420a285605242814081)) = box17503_10_gram597_run8 := by decide +kernel

private def box17503_10_gram597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram597_run8.bind (run row17503Orientation.signs 8 0x864086208420642042966084869292a182a0))).map Grid.toRows)
private def box17503_10_gram597_run16 : Option (Grid 11) := box17503_10_gram597_run16Rows.map Grid.ofRows
private theorem box17503_10_gram597_run16_eq : (box17503_10_gram597_run8.bind (run row17503Orientation.signs 8 0x864086208420642042966084869292a182a0)) = box17503_10_gram597_run16 := by decide +kernel

private def box17503_10_gram597_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram597_run16.bind (run row17503Orientation.signs 1 0x8640))).map Grid.toRows)
private def box17503_10_gram597_run24 : Option (Grid 11) := box17503_10_gram597_run24Rows.map Grid.ofRows
private theorem box17503_10_gram597_run24_eq : (box17503_10_gram597_run16.bind (run row17503Orientation.signs 1 0x8640)) = box17503_10_gram597_run24 := by decide +kernel

private theorem box17503_10_gram597_run : box17503_10_gram596_left.bind (run row17503Orientation.signs 25 0x864086208420642042966084869292a182a0a980648021806420a28560524281408184a082a042a0218050a882a5a285a081) = box17503_10_gram597_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x864086208420642042966084869292a182a0a980648021806420a28560524281408184a082a042a0218050a882a5a285a081 box17503_10_gram597_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x864086208420642042966084869292a182a0a980648021806420a285605242814081 box17503_10_gram597_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x864086208420642042966084869292a182a0 box17503_10_gram597_run16_eq (box17503_10_gram597_run24_eq)))

def box17503_10_gram597 : Tree 11 := .close 25 0x864086208420642042966084869292a182a0a980648021806420a28560524281408184a082a042a0218050a882a5a285a081
private theorem box17503_10_gram597_checked : box17503_10_gram597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram596_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram597_run (by decide +kernel)

private def box17503_10_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram596_right.bind (run row17503Orientation.signs 8 0x84a042a0a9806052408184a050a8a081))).map Grid.toRows)
private def box17503_10_gram598_run0 : Option (Grid 11) := box17503_10_gram598_run0Rows.map Grid.ofRows
private theorem box17503_10_gram598_run0_eq : (box17503_10_gram596_right.bind (run row17503Orientation.signs 8 0x84a042a0a9806052408184a050a8a081)) = box17503_10_gram598_run0 := by decide +kernel

private theorem box17503_10_gram598_run : box17503_10_gram596_right.bind (run row17503Orientation.signs 8 0x84a042a0a9806052408184a050a8a081) = box17503_10_gram598_run0 :=
  box17503_10_gram598_run0_eq

private def box17503_10_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram598_run0 0 0 1 8 (89578455714537) false).map Grid.toRows)
private def box17503_10_gram598_left : Option (Grid 11) := box17503_10_gram598_leftRows.map Grid.ofRows
private theorem box17503_10_gram598_left_eq : splitChild? row17503Orientation.signs box17503_10_gram598_run0 0 0 1 8 (89578455714537) false = box17503_10_gram598_left := by decide +kernel

private def box17503_10_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram598_run0 0 0 1 8 (89578455714537) true).map Grid.toRows)
private def box17503_10_gram598_right : Option (Grid 11) := box17503_10_gram598_rightRows.map Grid.ofRows
private theorem box17503_10_gram598_right_eq : splitChild? row17503Orientation.signs box17503_10_gram598_run0 0 0 1 8 (89578455714537) true = box17503_10_gram598_right := by decide +kernel

private def box17503_10_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram598_left.bind (run row17503Orientation.signs 8 0x908290529281908182a09580a2859184825492a14281a08180312180))).map Grid.toRows)
private def box17503_10_gram599_run0 : Option (Grid 11) := box17503_10_gram599_run0Rows.map Grid.ofRows
private theorem box17503_10_gram599_run0_eq : (box17503_10_gram598_left.bind (run row17503Orientation.signs 8 0x908290529281908182a09580a2859184825492a14281a08180312180)) = box17503_10_gram599_run0 := by decide +kernel

private def box17503_10_gram599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram599_run0.bind (run row17503Orientation.signs 6 0x908290529281908182a09580))).map Grid.toRows)
private def box17503_10_gram599_run8 : Option (Grid 11) := box17503_10_gram599_run8Rows.map Grid.ofRows
private theorem box17503_10_gram599_run8_eq : (box17503_10_gram599_run0.bind (run row17503Orientation.signs 6 0x908290529281908182a09580)) = box17503_10_gram599_run8 := by decide +kernel

private theorem box17503_10_gram599_run : box17503_10_gram598_left.bind (run row17503Orientation.signs 14 0x908290529281908182a09580a2859184825492a14281a08180312180) = box17503_10_gram599_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x908290529281908182a09580a2859184825492a14281a08180312180 box17503_10_gram599_run0_eq (box17503_10_gram599_run8_eq)

def box17503_10_gram599 : Tree 11 := .close 14 0x908290529281908182a09580a2859184825492a14281a08180312180
private theorem box17503_10_gram599_checked : box17503_10_gram599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram598_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram599_run (by decide +kernel)

private def box17503_10_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram598_right.bind (run row17503Orientation.signs 8 0x20966094908460848692905292a1a2814081a25184a082a0a98095806480218051a89184a0818031))).map Grid.toRows)
private def box17503_10_gram600_run0 : Option (Grid 11) := box17503_10_gram600_run0Rows.map Grid.ofRows
private theorem box17503_10_gram600_run0_eq : (box17503_10_gram598_right.bind (run row17503Orientation.signs 8 0x20966094908460848692905292a1a2814081a25184a082a0a98095806480218051a89184a0818031)) = box17503_10_gram600_run0 := by decide +kernel

private def box17503_10_gram600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram600_run0.bind (run row17503Orientation.signs 8 0x20966094908460848692905292a1a2814081a25184a082a0))).map Grid.toRows)
private def box17503_10_gram600_run8 : Option (Grid 11) := box17503_10_gram600_run8Rows.map Grid.ofRows
private theorem box17503_10_gram600_run8_eq : (box17503_10_gram600_run0.bind (run row17503Orientation.signs 8 0x20966094908460848692905292a1a2814081a25184a082a0)) = box17503_10_gram600_run8 := by decide +kernel

private def box17503_10_gram600_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram600_run8.bind (run row17503Orientation.signs 4 0x2096609490846084))).map Grid.toRows)
private def box17503_10_gram600_run16 : Option (Grid 11) := box17503_10_gram600_run16Rows.map Grid.ofRows
private theorem box17503_10_gram600_run16_eq : (box17503_10_gram600_run8.bind (run row17503Orientation.signs 4 0x2096609490846084)) = box17503_10_gram600_run16 := by decide +kernel

private theorem box17503_10_gram600_run : box17503_10_gram598_right.bind (run row17503Orientation.signs 20 0x20966094908460848692905292a1a2814081a25184a082a0a98095806480218051a89184a0818031) = box17503_10_gram600_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x20966094908460848692905292a1a2814081a25184a082a0a98095806480218051a89184a0818031 box17503_10_gram600_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x20966094908460848692905292a1a2814081a25184a082a0 box17503_10_gram600_run8_eq (box17503_10_gram600_run16_eq))

def box17503_10_gram600 : Tree 11 := .close 20 0x20966094908460848692905292a1a2814081a25184a082a0a98095806480218051a89184a0818031
private theorem box17503_10_gram600_checked : box17503_10_gram600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram598_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram600_run (by decide +kernel)

def box17503_10_gram598 : Tree 11 := .split 8 0x84a042a0a9806052408184a050a8a081 1 8 (89578455714537) box17503_10_gram599 box17503_10_gram600
private theorem box17503_10_gram598_checked : box17503_10_gram598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram596_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram598_run box17503_10_gram598_left_eq box17503_10_gram598_right_eq box17503_10_gram599_checked box17503_10_gram600_checked

def box17503_10_gram596 : Tree 11 := .split 5 0x9081904191a451a4a041 8 10 (-136319630653018) box17503_10_gram597 box17503_10_gram598
private theorem box17503_10_gram596_checked : box17503_10_gram596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram590_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram596_run box17503_10_gram596_left_eq box17503_10_gram596_right_eq box17503_10_gram597_checked box17503_10_gram598_checked

def box17503_10_gram590 : Tree 11 := .split 2 0x40818031 1 10 (136319630653016) box17503_10_gram591 box17503_10_gram596
private theorem box17503_10_gram590_checked : box17503_10_gram590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram588_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram590_run box17503_10_gram590_left_eq box17503_10_gram590_right_eq box17503_10_gram591_checked box17503_10_gram596_checked

def box17503_10_gram588 : Tree 11 := .split 4 0xa041408191a484a1 1 8 (77426478609897) box17503_10_gram589 box17503_10_gram590
private theorem box17503_10_gram588_checked : box17503_10_gram588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram578_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram588_run box17503_10_gram588_left_eq box17503_10_gram588_right_eq box17503_10_gram589_checked box17503_10_gram590_checked

def box17503_10_gram578 : Tree 11 := .split 2 0x82a5a285 1 10 (123794306852360) box17503_10_gram579 box17503_10_gram588
private theorem box17503_10_gram578_checked : box17503_10_gram578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram577_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram578_run box17503_10_gram578_left_eq box17503_10_gram578_right_eq box17503_10_gram579_checked box17503_10_gram588_checked

private theorem box17503_10_gram601_run : box17503_10_gram577_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram577_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram577_right

private def box17503_10_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram577_right 0 0 1 10 (123794306852360) false).map Grid.toRows)
private def box17503_10_gram601_left : Option (Grid 11) := box17503_10_gram601_leftRows.map Grid.ofRows
private theorem box17503_10_gram601_left_eq : splitChild? row17503Orientation.signs box17503_10_gram577_right 0 0 1 10 (123794306852360) false = box17503_10_gram601_left := by decide +kernel

private def box17503_10_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram577_right 0 0 1 10 (123794306852360) true).map Grid.toRows)
private def box17503_10_gram601_right : Option (Grid 11) := box17503_10_gram601_rightRows.map Grid.ofRows
private theorem box17503_10_gram601_right_eq : splitChild? row17503Orientation.signs box17503_10_gram577_right 0 0 1 10 (123794306852360) true = box17503_10_gram601_right := by decide +kernel

private def box17503_10_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram601_left.bind (run row17503Orientation.signs 8 0x9041918484a0408184a0a081a041408184a1))).map Grid.toRows)
private def box17503_10_gram602_run0 : Option (Grid 11) := box17503_10_gram602_run0Rows.map Grid.ofRows
private theorem box17503_10_gram602_run0_eq : (box17503_10_gram601_left.bind (run row17503Orientation.signs 8 0x9041918484a0408184a0a081a041408184a1)) = box17503_10_gram602_run0 := by decide +kernel

private def box17503_10_gram602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram602_run0.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
private def box17503_10_gram602_run8 : Option (Grid 11) := box17503_10_gram602_run8Rows.map Grid.ofRows
private theorem box17503_10_gram602_run8_eq : (box17503_10_gram602_run0.bind (run row17503Orientation.signs 1 0x9041)) = box17503_10_gram602_run8 := by decide +kernel

private theorem box17503_10_gram602_run : box17503_10_gram601_left.bind (run row17503Orientation.signs 9 0x9041918484a0408184a0a081a041408184a1) = box17503_10_gram602_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9041918484a0408184a0a081a041408184a1 box17503_10_gram602_run0_eq (box17503_10_gram602_run8_eq)

private def box17503_10_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram602_run8 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram602_left : Option (Grid 11) := box17503_10_gram602_leftRows.map Grid.ofRows
private theorem box17503_10_gram602_left_eq : splitChild? row17503Orientation.signs box17503_10_gram602_run8 0 0 1 8 (77426478609897) false = box17503_10_gram602_left := by decide +kernel

private def box17503_10_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram602_run8 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram602_right : Option (Grid 11) := box17503_10_gram602_rightRows.map Grid.ofRows
private theorem box17503_10_gram602_right_eq : splitChild? row17503Orientation.signs box17503_10_gram602_run8 0 0 1 8 (77426478609897) true = box17503_10_gram602_right := by decide +kernel

private def box17503_10_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram602_left.bind (run row17503Orientation.signs 8 0x932192a09180a940934043103210219821a77296a2859762905272a19381438192814081923182a095802130321021a8a28593849184908484a082a0a250431050a850a24381a08140818031))).map Grid.toRows)
private def box17503_10_gram603_run0 : Option (Grid 11) := box17503_10_gram603_run0Rows.map Grid.ofRows
private theorem box17503_10_gram603_run0_eq : (box17503_10_gram602_left.bind (run row17503Orientation.signs 8 0x932192a09180a940934043103210219821a77296a2859762905272a19381438192814081923182a095802130321021a8a28593849184908484a082a0a250431050a850a24381a08140818031)) = box17503_10_gram603_run0 := by decide +kernel

private def box17503_10_gram603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram603_run0.bind (run row17503Orientation.signs 8 0x932192a09180a940934043103210219821a77296a2859762905272a19381438192814081923182a095802130321021a8a28593849184908484a082a0))).map Grid.toRows)
private def box17503_10_gram603_run8 : Option (Grid 11) := box17503_10_gram603_run8Rows.map Grid.ofRows
private theorem box17503_10_gram603_run8_eq : (box17503_10_gram603_run0.bind (run row17503Orientation.signs 8 0x932192a09180a940934043103210219821a77296a2859762905272a19381438192814081923182a095802130321021a8a28593849184908484a082a0)) = box17503_10_gram603_run8 := by decide +kernel

private def box17503_10_gram603_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram603_run8.bind (run row17503Orientation.signs 8 0x932192a09180a940934043103210219821a77296a2859762905272a19381438192814081923182a095802130))).map Grid.toRows)
private def box17503_10_gram603_run16 : Option (Grid 11) := box17503_10_gram603_run16Rows.map Grid.ofRows
private theorem box17503_10_gram603_run16_eq : (box17503_10_gram603_run8.bind (run row17503Orientation.signs 8 0x932192a09180a940934043103210219821a77296a2859762905272a19381438192814081923182a095802130)) = box17503_10_gram603_run16 := by decide +kernel

private def box17503_10_gram603_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram603_run16.bind (run row17503Orientation.signs 8 0x932192a09180a940934043103210219821a77296a2859762905272a1))).map Grid.toRows)
private def box17503_10_gram603_run24 : Option (Grid 11) := box17503_10_gram603_run24Rows.map Grid.ofRows
private theorem box17503_10_gram603_run24_eq : (box17503_10_gram603_run16.bind (run row17503Orientation.signs 8 0x932192a09180a940934043103210219821a77296a2859762905272a1)) = box17503_10_gram603_run24 := by decide +kernel

private def box17503_10_gram603_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram603_run24.bind (run row17503Orientation.signs 6 0x932192a09180a94093404310))).map Grid.toRows)
private def box17503_10_gram603_run32 : Option (Grid 11) := box17503_10_gram603_run32Rows.map Grid.ofRows
private theorem box17503_10_gram603_run32_eq : (box17503_10_gram603_run24.bind (run row17503Orientation.signs 6 0x932192a09180a94093404310)) = box17503_10_gram603_run32 := by decide +kernel

private theorem box17503_10_gram603_run : box17503_10_gram602_left.bind (run row17503Orientation.signs 38 0x932192a09180a940934043103210219821a77296a2859762905272a19381438192814081923182a095802130321021a8a28593849184908484a082a0a250431050a850a24381a08140818031) = box17503_10_gram603_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x932192a09180a940934043103210219821a77296a2859762905272a19381438192814081923182a095802130321021a8a28593849184908484a082a0a250431050a850a24381a08140818031 box17503_10_gram603_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x932192a09180a940934043103210219821a77296a2859762905272a19381438192814081923182a095802130321021a8a28593849184908484a082a0 box17503_10_gram603_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x932192a09180a940934043103210219821a77296a2859762905272a19381438192814081923182a095802130 box17503_10_gram603_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x932192a09180a940934043103210219821a77296a2859762905272a1 box17503_10_gram603_run24_eq (box17503_10_gram603_run32_eq))))

def box17503_10_gram603 : Tree 11 := .close 38 0x932192a09180a940934043103210219821a77296a2859762905272a19381438192814081923182a095802130321021a8a28593849184908484a082a0a250431050a850a24381a08140818031
private theorem box17503_10_gram603_checked : box17503_10_gram603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram602_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram603_run (by decide +kernel)

private def box17503_10_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram602_right.bind (run row17503Orientation.signs 4 0x408184a0a0818031))).map Grid.toRows)
private def box17503_10_gram604_run0 : Option (Grid 11) := box17503_10_gram604_run0Rows.map Grid.ofRows
private theorem box17503_10_gram604_run0_eq : (box17503_10_gram602_right.bind (run row17503Orientation.signs 4 0x408184a0a0818031)) = box17503_10_gram604_run0 := by decide +kernel

private theorem box17503_10_gram604_run : box17503_10_gram602_right.bind (run row17503Orientation.signs 4 0x408184a0a0818031) = box17503_10_gram604_run0 :=
  box17503_10_gram604_run0_eq

private def box17503_10_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram604_run0 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram604_left : Option (Grid 11) := box17503_10_gram604_leftRows.map Grid.ofRows
private theorem box17503_10_gram604_left_eq : splitChild? row17503Orientation.signs box17503_10_gram604_run0 0 0 8 10 (-111268983051704) false = box17503_10_gram604_left := by decide +kernel

private def box17503_10_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram604_run0 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram604_right : Option (Grid 11) := box17503_10_gram604_rightRows.map Grid.ofRows
private theorem box17503_10_gram604_right_eq : splitChild? row17503Orientation.signs box17503_10_gram604_run0 0 0 8 10 (-111268983051704) true = box17503_10_gram604_right := by decide +kernel

private def box17503_10_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram604_left.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285a984918497819381827184a0723070a8a0879184718387a1408184a070a887a3a381408184a0))).map Grid.toRows)
private def box17503_10_gram605_run0 : Option (Grid 11) := box17503_10_gram605_run0Rows.map Grid.ofRows
private theorem box17503_10_gram605_run0_eq : (box17503_10_gram604_left.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285a984918497819381827184a0723070a8a0879184718387a1408184a070a887a3a381408184a0)) = box17503_10_gram605_run0 := by decide +kernel

private def box17503_10_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram605_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285a984918497819381827184a0723070a8a08791847183))).map Grid.toRows)
private def box17503_10_gram605_run8 : Option (Grid 11) := box17503_10_gram605_run8Rows.map Grid.ofRows
private theorem box17503_10_gram605_run8_eq : (box17503_10_gram605_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285a984918497819381827184a0723070a8a08791847183)) = box17503_10_gram605_run8 := by decide +kernel

private def box17503_10_gram605_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram605_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285a98491849781))).map Grid.toRows)
private def box17503_10_gram605_run16 : Option (Grid 11) := box17503_10_gram605_run16Rows.map Grid.ofRows
private theorem box17503_10_gram605_run16_eq : (box17503_10_gram605_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285a98491849781)) = box17503_10_gram605_run16 := by decide +kernel

private def box17503_10_gram605_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram605_run16.bind (run row17503Orientation.signs 1 0x9321))).map Grid.toRows)
private def box17503_10_gram605_run24 : Option (Grid 11) := box17503_10_gram605_run24Rows.map Grid.ofRows
private theorem box17503_10_gram605_run24_eq : (box17503_10_gram605_run16.bind (run row17503Orientation.signs 1 0x9321)) = box17503_10_gram605_run24 := by decide +kernel

private theorem box17503_10_gram605_run : box17503_10_gram604_left.bind (run row17503Orientation.signs 25 0x93212130321021a99276a285a984918497819381827184a0723070a8a0879184718387a1408184a070a887a3a381408184a0) = box17503_10_gram605_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x93212130321021a99276a285a984918497819381827184a0723070a8a0879184718387a1408184a070a887a3a381408184a0 box17503_10_gram605_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x93212130321021a99276a285a984918497819381827184a0723070a8a08791847183 box17503_10_gram605_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x93212130321021a99276a285a98491849781 box17503_10_gram605_run16_eq (box17503_10_gram605_run24_eq)))

def box17503_10_gram605 : Tree 11 := .close 25 0x93212130321021a99276a285a984918497819381827184a0723070a8a0879184718387a1408184a070a887a3a381408184a0
private theorem box17503_10_gram605_checked : box17503_10_gram605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram604_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram605_run (by decide +kernel)

private def box17503_10_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram604_right.bind (run row17503Orientation.signs 8 0x8094905240819231803184a032a021a09580a250215050a8a3875187a08791849084817350a287a175a193814081a251873184a021a075a871a851a870a8918487a3a381a081408184a0))).map Grid.toRows)
private def box17503_10_gram606_run0 : Option (Grid 11) := box17503_10_gram606_run0Rows.map Grid.ofRows
private theorem box17503_10_gram606_run0_eq : (box17503_10_gram604_right.bind (run row17503Orientation.signs 8 0x8094905240819231803184a032a021a09580a250215050a8a3875187a08791849084817350a287a175a193814081a251873184a021a075a871a851a870a8918487a3a381a081408184a0)) = box17503_10_gram606_run0 := by decide +kernel

private def box17503_10_gram606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram606_run0.bind (run row17503Orientation.signs 8 0x8094905240819231803184a032a021a09580a250215050a8a3875187a08791849084817350a287a175a193814081a251873184a021a075a871a8))).map Grid.toRows)
private def box17503_10_gram606_run8 : Option (Grid 11) := box17503_10_gram606_run8Rows.map Grid.ofRows
private theorem box17503_10_gram606_run8_eq : (box17503_10_gram606_run0.bind (run row17503Orientation.signs 8 0x8094905240819231803184a032a021a09580a250215050a8a3875187a08791849084817350a287a175a193814081a251873184a021a075a871a8)) = box17503_10_gram606_run8 := by decide +kernel

private def box17503_10_gram606_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram606_run8.bind (run row17503Orientation.signs 8 0x8094905240819231803184a032a021a09580a250215050a8a3875187a08791849084817350a287a175a1))).map Grid.toRows)
private def box17503_10_gram606_run16 : Option (Grid 11) := box17503_10_gram606_run16Rows.map Grid.ofRows
private theorem box17503_10_gram606_run16_eq : (box17503_10_gram606_run8.bind (run row17503Orientation.signs 8 0x8094905240819231803184a032a021a09580a250215050a8a3875187a08791849084817350a287a175a1)) = box17503_10_gram606_run16 := by decide +kernel

private def box17503_10_gram606_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram606_run16.bind (run row17503Orientation.signs 8 0x8094905240819231803184a032a021a09580a250215050a8a387))).map Grid.toRows)
private def box17503_10_gram606_run24 : Option (Grid 11) := box17503_10_gram606_run24Rows.map Grid.ofRows
private theorem box17503_10_gram606_run24_eq : (box17503_10_gram606_run16.bind (run row17503Orientation.signs 8 0x8094905240819231803184a032a021a09580a250215050a8a387)) = box17503_10_gram606_run24 := by decide +kernel

private def box17503_10_gram606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram606_run24.bind (run row17503Orientation.signs 5 0x80949052408192318031))).map Grid.toRows)
private def box17503_10_gram606_run32 : Option (Grid 11) := box17503_10_gram606_run32Rows.map Grid.ofRows
private theorem box17503_10_gram606_run32_eq : (box17503_10_gram606_run24.bind (run row17503Orientation.signs 5 0x80949052408192318031)) = box17503_10_gram606_run32 := by decide +kernel

private theorem box17503_10_gram606_run : box17503_10_gram604_right.bind (run row17503Orientation.signs 37 0x8094905240819231803184a032a021a09580a250215050a8a3875187a08791849084817350a287a175a193814081a251873184a021a075a871a851a870a8918487a3a381a081408184a0) = box17503_10_gram606_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8094905240819231803184a032a021a09580a250215050a8a3875187a08791849084817350a287a175a193814081a251873184a021a075a871a851a870a8918487a3a381a081408184a0 box17503_10_gram606_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8094905240819231803184a032a021a09580a250215050a8a3875187a08791849084817350a287a175a193814081a251873184a021a075a871a8 box17503_10_gram606_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8094905240819231803184a032a021a09580a250215050a8a3875187a08791849084817350a287a175a1 box17503_10_gram606_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905240819231803184a032a021a09580a250215050a8a387 box17503_10_gram606_run24_eq (box17503_10_gram606_run32_eq))))

def box17503_10_gram606 : Tree 11 := .close 37 0x8094905240819231803184a032a021a09580a250215050a8a3875187a08791849084817350a287a175a193814081a251873184a021a075a871a851a870a8918487a3a381a081408184a0
private theorem box17503_10_gram606_checked : box17503_10_gram606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram604_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram606_run (by decide +kernel)

def box17503_10_gram604 : Tree 11 := .split 4 0x408184a0a0818031 8 10 (-111268983051704) box17503_10_gram605 box17503_10_gram606
private theorem box17503_10_gram604_checked : box17503_10_gram604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram602_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram604_run box17503_10_gram604_left_eq box17503_10_gram604_right_eq box17503_10_gram605_checked box17503_10_gram606_checked

def box17503_10_gram602 : Tree 11 := .split 9 0x9041918484a0408184a0a081a041408184a1 1 8 (77426478609897) box17503_10_gram603 box17503_10_gram604
private theorem box17503_10_gram602_checked : box17503_10_gram602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram601_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram602_run box17503_10_gram602_left_eq box17503_10_gram602_right_eq box17503_10_gram603_checked box17503_10_gram604_checked

private def box17503_10_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram601_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_10_gram607_run0 : Option (Grid 11) := box17503_10_gram607_run0Rows.map Grid.ofRows
private theorem box17503_10_gram607_run0_eq : (box17503_10_gram601_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_10_gram607_run0 := by decide +kernel

private theorem box17503_10_gram607_run : box17503_10_gram601_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_10_gram607_run0 :=
  box17503_10_gram607_run0_eq

private def box17503_10_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram607_run0 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram607_left : Option (Grid 11) := box17503_10_gram607_leftRows.map Grid.ofRows
private theorem box17503_10_gram607_left_eq : splitChild? row17503Orientation.signs box17503_10_gram607_run0 0 0 1 8 (77426478609897) false = box17503_10_gram607_left := by decide +kernel

private def box17503_10_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram607_run0 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram607_right : Option (Grid 11) := box17503_10_gram607_rightRows.map Grid.ofRows
private theorem box17503_10_gram607_right_eq : splitChild? row17503Orientation.signs box17503_10_gram607_run0 0 0 1 8 (77426478609897) true = box17503_10_gram607_right := by decide +kernel

private def box17503_10_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram607_left.bind (run row17503Orientation.signs 8 0x2130321043814081904184a021a0a0818031))).map Grid.toRows)
private def box17503_10_gram608_run0 : Option (Grid 11) := box17503_10_gram608_run0Rows.map Grid.ofRows
private theorem box17503_10_gram608_run0_eq : (box17503_10_gram607_left.bind (run row17503Orientation.signs 8 0x2130321043814081904184a021a0a0818031)) = box17503_10_gram608_run0 := by decide +kernel

private def box17503_10_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram608_run0.bind (run row17503Orientation.signs 1 0x2130))).map Grid.toRows)
private def box17503_10_gram608_run8 : Option (Grid 11) := box17503_10_gram608_run8Rows.map Grid.ofRows
private theorem box17503_10_gram608_run8_eq : (box17503_10_gram608_run0.bind (run row17503Orientation.signs 1 0x2130)) = box17503_10_gram608_run8 := by decide +kernel

private theorem box17503_10_gram608_run : box17503_10_gram607_left.bind (run row17503Orientation.signs 9 0x2130321043814081904184a021a0a0818031) = box17503_10_gram608_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x2130321043814081904184a021a0a0818031 box17503_10_gram608_run0_eq (box17503_10_gram608_run8_eq)

private def box17503_10_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram608_run8 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram608_left : Option (Grid 11) := box17503_10_gram608_leftRows.map Grid.ofRows
private theorem box17503_10_gram608_left_eq : splitChild? row17503Orientation.signs box17503_10_gram608_run8 0 0 8 10 (-111268983051704) false = box17503_10_gram608_left := by decide +kernel

private def box17503_10_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram608_run8 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram608_right : Option (Grid 11) := box17503_10_gram608_rightRows.map Grid.ofRows
private theorem box17503_10_gram608_right_eq : splitChild? row17503Orientation.signs box17503_10_gram608_run8 0 0 8 10 (-111268983051704) true = box17503_10_gram608_right := by decide +kernel

private def box17503_10_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram608_left.bind (run row17503Orientation.signs 8 0xa052a291a98121808240421050a882a5918484a042a0))).map Grid.toRows)
private def box17503_10_gram609_run0 : Option (Grid 11) := box17503_10_gram609_run0Rows.map Grid.ofRows
private theorem box17503_10_gram609_run0_eq : (box17503_10_gram608_left.bind (run row17503Orientation.signs 8 0xa052a291a98121808240421050a882a5918484a042a0)) = box17503_10_gram609_run0 := by decide +kernel

private def box17503_10_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram609_run0.bind (run row17503Orientation.signs 3 0xa052a291a981))).map Grid.toRows)
private def box17503_10_gram609_run8 : Option (Grid 11) := box17503_10_gram609_run8Rows.map Grid.ofRows
private theorem box17503_10_gram609_run8_eq : (box17503_10_gram609_run0.bind (run row17503Orientation.signs 3 0xa052a291a981)) = box17503_10_gram609_run8 := by decide +kernel

private theorem box17503_10_gram609_run : box17503_10_gram608_left.bind (run row17503Orientation.signs 11 0xa052a291a98121808240421050a882a5918484a042a0) = box17503_10_gram609_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa052a291a98121808240421050a882a5918484a042a0 box17503_10_gram609_run0_eq (box17503_10_gram609_run8_eq)

def box17503_10_gram609 : Tree 11 := .close 11 0xa052a291a98121808240421050a882a5918484a042a0
private theorem box17503_10_gram609_checked : box17503_10_gram609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram608_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram609_run (by decide +kernel)

private def box17503_10_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram608_right.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a25050a893849184908450a24381a0814081a34184a04310))).map Grid.toRows)
private def box17503_10_gram610_run0 : Option (Grid 11) := box17503_10_gram610_run0Rows.map Grid.ofRows
private theorem box17503_10_gram610_run0_eq : (box17503_10_gram608_right.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a25050a893849184908450a24381a0814081a34184a04310)) = box17503_10_gram610_run0 := by decide +kernel

private def box17503_10_gram610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram610_run0.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a25050a893849184))).map Grid.toRows)
private def box17503_10_gram610_run8 : Option (Grid 11) := box17503_10_gram610_run8Rows.map Grid.ofRows
private theorem box17503_10_gram610_run8_eq : (box17503_10_gram610_run0.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a25050a893849184)) = box17503_10_gram610_run8 := by decide +kernel

private def box17503_10_gram610_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram610_run8.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_10_gram610_run16 : Option (Grid 11) := box17503_10_gram610_run16Rows.map Grid.ofRows
private theorem box17503_10_gram610_run16_eq : (box17503_10_gram610_run8.bind (run row17503Orientation.signs 1 0x9052)) = box17503_10_gram610_run16 := by decide +kernel

private theorem box17503_10_gram610_run : box17503_10_gram608_right.bind (run row17503Orientation.signs 17 0x9052923132a021a09580a25050a893849184908450a24381a0814081a34184a04310) = box17503_10_gram610_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9052923132a021a09580a25050a893849184908450a24381a0814081a34184a04310 box17503_10_gram610_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9052923132a021a09580a25050a893849184 box17503_10_gram610_run8_eq (box17503_10_gram610_run16_eq))

def box17503_10_gram610 : Tree 11 := .close 17 0x9052923132a021a09580a25050a893849184908450a24381a0814081a34184a04310
private theorem box17503_10_gram610_checked : box17503_10_gram610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram608_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram610_run (by decide +kernel)

def box17503_10_gram608 : Tree 11 := .split 9 0x2130321043814081904184a021a0a0818031 8 10 (-111268983051704) box17503_10_gram609 box17503_10_gram610
private theorem box17503_10_gram608_checked : box17503_10_gram608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram607_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram608_run box17503_10_gram608_left_eq box17503_10_gram608_right_eq box17503_10_gram609_checked box17503_10_gram610_checked

private def box17503_10_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram607_right.bind (run row17503Orientation.signs 5 0x9041408184a0a0818031))).map Grid.toRows)
private def box17503_10_gram611_run0 : Option (Grid 11) := box17503_10_gram611_run0Rows.map Grid.ofRows
private theorem box17503_10_gram611_run0_eq : (box17503_10_gram607_right.bind (run row17503Orientation.signs 5 0x9041408184a0a0818031)) = box17503_10_gram611_run0 := by decide +kernel

private theorem box17503_10_gram611_run : box17503_10_gram607_right.bind (run row17503Orientation.signs 5 0x9041408184a0a0818031) = box17503_10_gram611_run0 :=
  box17503_10_gram611_run0_eq

private def box17503_10_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram611_run0 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram611_left : Option (Grid 11) := box17503_10_gram611_leftRows.map Grid.ofRows
private theorem box17503_10_gram611_left_eq : splitChild? row17503Orientation.signs box17503_10_gram611_run0 0 0 8 10 (-111268983051704) false = box17503_10_gram611_left := by decide +kernel

private def box17503_10_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram611_run0 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram611_right : Option (Grid 11) := box17503_10_gram611_rightRows.map Grid.ofRows
private theorem box17503_10_gram611_right_eq : splitChild? row17503Orientation.signs box17503_10_gram611_run0 0 0 8 10 (-111268983051704) true = box17503_10_gram611_right := by decide +kernel

private def box17503_10_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram611_left.bind (run row17503Orientation.signs 7 0x5198958050a882a59084408184a0))).map Grid.toRows)
private def box17503_10_gram612_run0 : Option (Grid 11) := box17503_10_gram612_run0Rows.map Grid.ofRows
private theorem box17503_10_gram612_run0_eq : (box17503_10_gram611_left.bind (run row17503Orientation.signs 7 0x5198958050a882a59084408184a0)) = box17503_10_gram612_run0 := by decide +kernel

private theorem box17503_10_gram612_run : box17503_10_gram611_left.bind (run row17503Orientation.signs 7 0x5198958050a882a59084408184a0) = box17503_10_gram612_run0 :=
  box17503_10_gram612_run0_eq

private def box17503_10_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram612_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram612_left : Option (Grid 11) := box17503_10_gram612_leftRows.map Grid.ofRows
private theorem box17503_10_gram612_left_eq : splitChild? row17503Orientation.signs box17503_10_gram612_run0 0 0 1 10 (136319630653016) false = box17503_10_gram612_left := by decide +kernel

private def box17503_10_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram612_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram612_right : Option (Grid 11) := box17503_10_gram612_rightRows.map Grid.ofRows
private theorem box17503_10_gram612_right_eq : splitChild? row17503Orientation.signs box17503_10_gram612_run0 0 0 1 10 (136319630653016) true = box17503_10_gram612_right := by decide +kernel

private def box17503_10_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram612_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a2857285a9819781938182a075a8a2515198918487a184a0958051a850a887a3a381a081))).map Grid.toRows)
private def box17503_10_gram613_run0 : Option (Grid 11) := box17503_10_gram613_run0Rows.map Grid.ofRows
private theorem box17503_10_gram613_run0_eq : (box17503_10_gram612_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a2857285a9819781938182a075a8a2515198918487a184a0958051a850a887a3a381a081)) = box17503_10_gram613_run0 := by decide +kernel

private def box17503_10_gram613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram613_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a2857285a9819781938182a075a8a25151989184))).map Grid.toRows)
private def box17503_10_gram613_run8 : Option (Grid 11) := box17503_10_gram613_run8Rows.map Grid.ofRows
private theorem box17503_10_gram613_run8_eq : (box17503_10_gram613_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a2857285a9819781938182a075a8a25151989184)) = box17503_10_gram613_run8 := by decide +kernel

private def box17503_10_gram613_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram613_run8.bind (run row17503Orientation.signs 6 0x321032a921a99276a2857285))).map Grid.toRows)
private def box17503_10_gram613_run16 : Option (Grid 11) := box17503_10_gram613_run16Rows.map Grid.ofRows
private theorem box17503_10_gram613_run16_eq : (box17503_10_gram613_run8.bind (run row17503Orientation.signs 6 0x321032a921a99276a2857285)) = box17503_10_gram613_run16 := by decide +kernel

private theorem box17503_10_gram613_run : box17503_10_gram612_left.bind (run row17503Orientation.signs 22 0x321032a921a99276a2857285a9819781938182a075a8a2515198918487a184a0958051a850a887a3a381a081) = box17503_10_gram613_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921a99276a2857285a9819781938182a075a8a2515198918487a184a0958051a850a887a3a381a081 box17503_10_gram613_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a99276a2857285a9819781938182a075a8a25151989184 box17503_10_gram613_run8_eq (box17503_10_gram613_run16_eq))

def box17503_10_gram613 : Tree 11 := .close 22 0x321032a921a99276a2857285a9819781938182a075a8a2515198918487a184a0958051a850a887a3a381a081
private theorem box17503_10_gram613_checked : box17503_10_gram613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram612_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram613_run (by decide +kernel)

private def box17503_10_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram612_right.bind (run row17503Orientation.signs 5 0x918484a0605250a8a041))).map Grid.toRows)
private def box17503_10_gram614_run0 : Option (Grid 11) := box17503_10_gram614_run0Rows.map Grid.ofRows
private theorem box17503_10_gram614_run0_eq : (box17503_10_gram612_right.bind (run row17503Orientation.signs 5 0x918484a0605250a8a041)) = box17503_10_gram614_run0 := by decide +kernel

private theorem box17503_10_gram614_run : box17503_10_gram612_right.bind (run row17503Orientation.signs 5 0x918484a0605250a8a041) = box17503_10_gram614_run0 :=
  box17503_10_gram614_run0_eq

private def box17503_10_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram614_run0 0 0 1 8 (89578455714537) false).map Grid.toRows)
private def box17503_10_gram614_left : Option (Grid 11) := box17503_10_gram614_leftRows.map Grid.ofRows
private theorem box17503_10_gram614_left_eq : splitChild? row17503Orientation.signs box17503_10_gram614_run0 0 0 1 8 (89578455714537) false = box17503_10_gram614_left := by decide +kernel

private def box17503_10_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram614_run0 0 0 1 8 (89578455714537) true).map Grid.toRows)
private def box17503_10_gram614_right : Option (Grid 11) := box17503_10_gram614_rightRows.map Grid.ofRows
private theorem box17503_10_gram614_right_eq : splitChild? row17503Orientation.signs box17503_10_gram614_run0 0 0 1 8 (89578455714537) true = box17503_10_gram614_right := by decide +kernel

private def box17503_10_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram614_left.bind (run row17503Orientation.signs 8 0x609490849052605292a1a9814081a25184a064802180215051a850a89184a08140818031))).map Grid.toRows)
private def box17503_10_gram615_run0 : Option (Grid 11) := box17503_10_gram615_run0Rows.map Grid.ofRows
private theorem box17503_10_gram615_run0_eq : (box17503_10_gram614_left.bind (run row17503Orientation.signs 8 0x609490849052605292a1a9814081a25184a064802180215051a850a89184a08140818031)) = box17503_10_gram615_run0 := by decide +kernel

private def box17503_10_gram615_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram615_run0.bind (run row17503Orientation.signs 8 0x609490849052605292a1a9814081a25184a06480))).map Grid.toRows)
private def box17503_10_gram615_run8 : Option (Grid 11) := box17503_10_gram615_run8Rows.map Grid.ofRows
private theorem box17503_10_gram615_run8_eq : (box17503_10_gram615_run0.bind (run row17503Orientation.signs 8 0x609490849052605292a1a9814081a25184a06480)) = box17503_10_gram615_run8 := by decide +kernel

private def box17503_10_gram615_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram615_run8.bind (run row17503Orientation.signs 2 0x60949084))).map Grid.toRows)
private def box17503_10_gram615_run16 : Option (Grid 11) := box17503_10_gram615_run16Rows.map Grid.ofRows
private theorem box17503_10_gram615_run16_eq : (box17503_10_gram615_run8.bind (run row17503Orientation.signs 2 0x60949084)) = box17503_10_gram615_run16 := by decide +kernel

private theorem box17503_10_gram615_run : box17503_10_gram614_left.bind (run row17503Orientation.signs 18 0x609490849052605292a1a9814081a25184a064802180215051a850a89184a08140818031) = box17503_10_gram615_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x609490849052605292a1a9814081a25184a064802180215051a850a89184a08140818031 box17503_10_gram615_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x609490849052605292a1a9814081a25184a06480 box17503_10_gram615_run8_eq (box17503_10_gram615_run16_eq))

def box17503_10_gram615 : Tree 11 := .close 18 0x609490849052605292a1a9814081a25184a064802180215051a850a89184a08140818031
private theorem box17503_10_gram615_checked : box17503_10_gram615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram614_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram615_run (by decide +kernel)

private def box17503_10_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram614_right.bind (run row17503Orientation.signs 8 0x209660946084905292a1a25184a064802180215051a850a89184a98140818031))).map Grid.toRows)
private def box17503_10_gram616_run0 : Option (Grid 11) := box17503_10_gram616_run0Rows.map Grid.ofRows
private theorem box17503_10_gram616_run0_eq : (box17503_10_gram614_right.bind (run row17503Orientation.signs 8 0x209660946084905292a1a25184a064802180215051a850a89184a98140818031)) = box17503_10_gram616_run0 := by decide +kernel

private def box17503_10_gram616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram616_run0.bind (run row17503Orientation.signs 8 0x209660946084905292a1a25184a06480))).map Grid.toRows)
private def box17503_10_gram616_run8 : Option (Grid 11) := box17503_10_gram616_run8Rows.map Grid.ofRows
private theorem box17503_10_gram616_run8_eq : (box17503_10_gram616_run0.bind (run row17503Orientation.signs 8 0x209660946084905292a1a25184a06480)) = box17503_10_gram616_run8 := by decide +kernel

private theorem box17503_10_gram616_run : box17503_10_gram614_right.bind (run row17503Orientation.signs 16 0x209660946084905292a1a25184a064802180215051a850a89184a98140818031) = box17503_10_gram616_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x209660946084905292a1a25184a064802180215051a850a89184a98140818031 box17503_10_gram616_run0_eq (box17503_10_gram616_run8_eq)

def box17503_10_gram616 : Tree 11 := .close 16 0x209660946084905292a1a25184a064802180215051a850a89184a98140818031
private theorem box17503_10_gram616_checked : box17503_10_gram616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram614_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram616_run (by decide +kernel)

def box17503_10_gram614 : Tree 11 := .split 5 0x918484a0605250a8a041 1 8 (89578455714537) box17503_10_gram615 box17503_10_gram616
private theorem box17503_10_gram614_checked : box17503_10_gram614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram612_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram614_run box17503_10_gram614_left_eq box17503_10_gram614_right_eq box17503_10_gram615_checked box17503_10_gram616_checked

def box17503_10_gram612 : Tree 11 := .split 7 0x5198958050a882a59084408184a0 1 10 (136319630653016) box17503_10_gram613 box17503_10_gram614
private theorem box17503_10_gram612_checked : box17503_10_gram612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram611_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram612_run box17503_10_gram612_left_eq box17503_10_gram612_right_eq box17503_10_gram613_checked box17503_10_gram614_checked

private def box17503_10_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram611_right.bind (run row17503Orientation.signs 6 0x5198958050a89084a08184a0))).map Grid.toRows)
private def box17503_10_gram617_run0 : Option (Grid 11) := box17503_10_gram617_run0Rows.map Grid.ofRows
private theorem box17503_10_gram617_run0_eq : (box17503_10_gram611_right.bind (run row17503Orientation.signs 6 0x5198958050a89084a08184a0)) = box17503_10_gram617_run0 := by decide +kernel

private theorem box17503_10_gram617_run : box17503_10_gram611_right.bind (run row17503Orientation.signs 6 0x5198958050a89084a08184a0) = box17503_10_gram617_run0 :=
  box17503_10_gram617_run0_eq

private def box17503_10_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram617_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram617_left : Option (Grid 11) := box17503_10_gram617_leftRows.map Grid.ofRows
private theorem box17503_10_gram617_left_eq : splitChild? row17503Orientation.signs box17503_10_gram617_run0 0 0 1 10 (136319630653016) false = box17503_10_gram617_left := by decide +kernel

private def box17503_10_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram617_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram617_right : Option (Grid 11) := box17503_10_gram617_rightRows.map Grid.ofRows
private theorem box17503_10_gram617_right_eq : splitChild? row17503Orientation.signs box17503_10_gram617_run0 0 0 1 10 (136319630653016) true = box17503_10_gram617_right := by decide +kernel

private def box17503_10_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram617_left.bind (run row17503Orientation.signs 8 0x927692857285978182a09580a28591849084718387a175a182a1a25184a021a075a851a887a3a381a081))).map Grid.toRows)
private def box17503_10_gram618_run0 : Option (Grid 11) := box17503_10_gram618_run0Rows.map Grid.ofRows
private theorem box17503_10_gram618_run0_eq : (box17503_10_gram617_left.bind (run row17503Orientation.signs 8 0x927692857285978182a09580a28591849084718387a175a182a1a25184a021a075a851a887a3a381a081)) = box17503_10_gram618_run0 := by decide +kernel

private def box17503_10_gram618_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram618_run0.bind (run row17503Orientation.signs 8 0x927692857285978182a09580a28591849084718387a175a182a1))).map Grid.toRows)
private def box17503_10_gram618_run8 : Option (Grid 11) := box17503_10_gram618_run8Rows.map Grid.ofRows
private theorem box17503_10_gram618_run8_eq : (box17503_10_gram618_run0.bind (run row17503Orientation.signs 8 0x927692857285978182a09580a28591849084718387a175a182a1)) = box17503_10_gram618_run8 := by decide +kernel

private def box17503_10_gram618_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram618_run8.bind (run row17503Orientation.signs 5 0x927692857285978182a0))).map Grid.toRows)
private def box17503_10_gram618_run16 : Option (Grid 11) := box17503_10_gram618_run16Rows.map Grid.ofRows
private theorem box17503_10_gram618_run16_eq : (box17503_10_gram618_run8.bind (run row17503Orientation.signs 5 0x927692857285978182a0)) = box17503_10_gram618_run16 := by decide +kernel

private theorem box17503_10_gram618_run : box17503_10_gram617_left.bind (run row17503Orientation.signs 21 0x927692857285978182a09580a28591849084718387a175a182a1a25184a021a075a851a887a3a381a081) = box17503_10_gram618_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x927692857285978182a09580a28591849084718387a175a182a1a25184a021a075a851a887a3a381a081 box17503_10_gram618_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x927692857285978182a09580a28591849084718387a175a182a1 box17503_10_gram618_run8_eq (box17503_10_gram618_run16_eq))

def box17503_10_gram618 : Tree 11 := .close 21 0x927692857285978182a09580a28591849084718387a175a182a1a25184a021a075a851a887a3a381a081
private theorem box17503_10_gram618_checked : box17503_10_gram618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram617_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram618_run (by decide +kernel)

private def box17503_10_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram617_right.bind (run row17503Orientation.signs 8 0x905292a121a021a9a285a98182a0958091849084a25184a051a8a041))).map Grid.toRows)
private def box17503_10_gram619_run0 : Option (Grid 11) := box17503_10_gram619_run0Rows.map Grid.ofRows
private theorem box17503_10_gram619_run0_eq : (box17503_10_gram617_right.bind (run row17503Orientation.signs 8 0x905292a121a021a9a285a98182a0958091849084a25184a051a8a041)) = box17503_10_gram619_run0 := by decide +kernel

private def box17503_10_gram619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram619_run0.bind (run row17503Orientation.signs 6 0x905292a121a021a9a285a981))).map Grid.toRows)
private def box17503_10_gram619_run8 : Option (Grid 11) := box17503_10_gram619_run8Rows.map Grid.ofRows
private theorem box17503_10_gram619_run8_eq : (box17503_10_gram619_run0.bind (run row17503Orientation.signs 6 0x905292a121a021a9a285a981)) = box17503_10_gram619_run8 := by decide +kernel

private theorem box17503_10_gram619_run : box17503_10_gram617_right.bind (run row17503Orientation.signs 14 0x905292a121a021a9a285a98182a0958091849084a25184a051a8a041) = box17503_10_gram619_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x905292a121a021a9a285a98182a0958091849084a25184a051a8a041 box17503_10_gram619_run0_eq (box17503_10_gram619_run8_eq)

def box17503_10_gram619 : Tree 11 := .close 14 0x905292a121a021a9a285a98182a0958091849084a25184a051a8a041
private theorem box17503_10_gram619_checked : box17503_10_gram619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram617_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram619_run (by decide +kernel)

def box17503_10_gram617 : Tree 11 := .split 6 0x5198958050a89084a08184a0 1 10 (136319630653016) box17503_10_gram618 box17503_10_gram619
private theorem box17503_10_gram617_checked : box17503_10_gram617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram611_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram617_run box17503_10_gram617_left_eq box17503_10_gram617_right_eq box17503_10_gram618_checked box17503_10_gram619_checked

def box17503_10_gram611 : Tree 11 := .split 5 0x9041408184a0a0818031 8 10 (-111268983051704) box17503_10_gram612 box17503_10_gram617
private theorem box17503_10_gram611_checked : box17503_10_gram611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram607_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram611_run box17503_10_gram611_left_eq box17503_10_gram611_right_eq box17503_10_gram612_checked box17503_10_gram617_checked

def box17503_10_gram607 : Tree 11 := .split 3 0xa041408184a1 1 8 (77426478609897) box17503_10_gram608 box17503_10_gram611
private theorem box17503_10_gram607_checked : box17503_10_gram607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram601_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram607_run box17503_10_gram607_left_eq box17503_10_gram607_right_eq box17503_10_gram608_checked box17503_10_gram611_checked

def box17503_10_gram601 : Tree 11 := .split 0 0x0 1 10 (123794306852360) box17503_10_gram602 box17503_10_gram607
private theorem box17503_10_gram601_checked : box17503_10_gram601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram577_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram601_run box17503_10_gram601_left_eq box17503_10_gram601_right_eq box17503_10_gram602_checked box17503_10_gram607_checked

def box17503_10_gram577 : Tree 11 := .split 1 0x8031 8 10 (-123794306852361) box17503_10_gram578 box17503_10_gram601
private theorem box17503_10_gram577_checked : box17503_10_gram577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram567_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram577_run box17503_10_gram577_left_eq box17503_10_gram577_right_eq box17503_10_gram578_checked box17503_10_gram601_checked

def box17503_10_gram567 : Tree 11 := .split 0 0x0 1 8 (53122524400617) box17503_10_gram568 box17503_10_gram577
theorem box17503_10_gram567_checked : box17503_10_gram567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram539_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram567_run box17503_10_gram567_left_eq box17503_10_gram567_right_eq box17503_10_gram568_checked box17503_10_gram577_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
