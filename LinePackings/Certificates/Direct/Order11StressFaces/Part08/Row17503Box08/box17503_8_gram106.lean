module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram106_run : box17503_8_gram105_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram105_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram105_left

private def box17503_8_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram105_left 0 0 1 10 (71858036567557) false).map Grid.toRows)
private def box17503_8_gram106_left : Option (Grid 11) := box17503_8_gram106_leftRows.map Grid.ofRows
private theorem box17503_8_gram106_left_eq : splitChild? row17503Orientation.signs box17503_8_gram105_left 0 0 1 10 (71858036567557) false = box17503_8_gram106_left := by decide +kernel

private def box17503_8_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram105_left 0 0 1 10 (71858036567557) true).map Grid.toRows)
private def box17503_8_gram106_right : Option (Grid 11) := box17503_8_gram106_rightRows.map Grid.ofRows
private theorem box17503_8_gram106_right_eq : splitChild? row17503Orientation.signs box17503_8_gram105_left 0 0 1 10 (71858036567557) true = box17503_8_gram106_right := by decide +kernel

private def box17503_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram106_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_8_gram107_run0 : Option (Grid 11) := box17503_8_gram107_run0Rows.map Grid.ofRows
private theorem box17503_8_gram107_run0_eq : (box17503_8_gram106_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_8_gram107_run0 := by decide +kernel

private theorem box17503_8_gram107_run : box17503_8_gram106_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_8_gram107_run0 :=
  box17503_8_gram107_run0_eq

private def box17503_8_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram107_run0 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram107_left : Option (Grid 11) := box17503_8_gram107_leftRows.map Grid.ofRows
private theorem box17503_8_gram107_left_eq : splitChild? row17503Orientation.signs box17503_8_gram107_run0 0 0 8 10 (-172840822932960) false = box17503_8_gram107_left := by decide +kernel

private def box17503_8_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram107_run0 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram107_right : Option (Grid 11) := box17503_8_gram107_rightRows.map Grid.ofRows
private theorem box17503_8_gram107_right_eq : splitChild? row17503Orientation.signs box17503_8_gram107_run0 0 0 8 10 (-172840822932960) true = box17503_8_gram107_right := by decide +kernel

private def box17503_8_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram107_left.bind (run row17503Orientation.signs 2 0x918484a1))).map Grid.toRows)
private def box17503_8_gram108_run0 : Option (Grid 11) := box17503_8_gram108_run0Rows.map Grid.ofRows
private theorem box17503_8_gram108_run0_eq : (box17503_8_gram107_left.bind (run row17503Orientation.signs 2 0x918484a1)) = box17503_8_gram108_run0 := by decide +kernel

private theorem box17503_8_gram108_run : box17503_8_gram107_left.bind (run row17503Orientation.signs 2 0x918484a1) = box17503_8_gram108_run0 :=
  box17503_8_gram108_run0_eq

private def box17503_8_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram108_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram108_left : Option (Grid 11) := box17503_8_gram108_leftRows.map Grid.ofRows
private theorem box17503_8_gram108_left_eq : splitChild? row17503Orientation.signs box17503_8_gram108_run0 0 0 1 8 (124662301298082) false = box17503_8_gram108_left := by decide +kernel

private def box17503_8_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram108_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram108_right : Option (Grid 11) := box17503_8_gram108_rightRows.map Grid.ofRows
private theorem box17503_8_gram108_right_eq : splitChild? row17503Orientation.signs box17503_8_gram108_run0 0 0 1 8 (124662301298082) true = box17503_8_gram108_right := by decide +kernel

private def box17503_8_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram108_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a1a2718231a9803210729697a192a1a081a04190412180a9849184908484a140818031))).map Grid.toRows)
private def box17503_8_gram109_run0 : Option (Grid 11) := box17503_8_gram109_run0Rows.map Grid.ofRows
private theorem box17503_8_gram109_run0_eq : (box17503_8_gram108_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a1a2718231a9803210729697a192a1a081a04190412180a9849184908484a140818031)) = box17503_8_gram109_run0 := by decide +kernel

private def box17503_8_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram109_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a1a2718231a9803210729697a192a1a081a041))).map Grid.toRows)
private def box17503_8_gram109_run8 : Option (Grid 11) := box17503_8_gram109_run8Rows.map Grid.ofRows
private theorem box17503_8_gram109_run8_eq : (box17503_8_gram109_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a1a2718231a9803210729697a192a1a081a041)) = box17503_8_gram109_run8 := by decide +kernel

private def box17503_8_gram109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram109_run8.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a1a271))).map Grid.toRows)
private def box17503_8_gram109_run16 : Option (Grid 11) := box17503_8_gram109_run16Rows.map Grid.ofRows
private theorem box17503_8_gram109_run16_eq : (box17503_8_gram109_run8.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a1a271)) = box17503_8_gram109_run16 := by decide +kernel

private theorem box17503_8_gram109_run : box17503_8_gram108_left.bind (run row17503Orientation.signs 24 0x21a72187729682a5a28597a192a1a2718231a9803210729697a192a1a081a04190412180a9849184908484a140818031) = box17503_8_gram109_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a72187729682a5a28597a192a1a2718231a9803210729697a192a1a081a04190412180a9849184908484a140818031 box17503_8_gram109_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a72187729682a5a28597a192a1a2718231a9803210729697a192a1a081a041 box17503_8_gram109_run8_eq (box17503_8_gram109_run16_eq))

def box17503_8_gram109 : Tree 11 := .close 24 0x21a72187729682a5a28597a192a1a2718231a9803210729697a192a1a081a04190412180a9849184908484a140818031
private theorem box17503_8_gram109_checked : box17503_8_gram109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram108_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram109_run (by decide +kernel)

private def box17503_8_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram108_right.bind (run row17503Orientation.signs 8 0x90a1a98090a1a98090a1a04140319184908384a1a98193814381a0818031))).map Grid.toRows)
private def box17503_8_gram110_run0 : Option (Grid 11) := box17503_8_gram110_run0Rows.map Grid.ofRows
private theorem box17503_8_gram110_run0_eq : (box17503_8_gram108_right.bind (run row17503Orientation.signs 8 0x90a1a98090a1a98090a1a04140319184908384a1a98193814381a0818031)) = box17503_8_gram110_run0 := by decide +kernel

private def box17503_8_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram110_run0.bind (run row17503Orientation.signs 7 0x90a1a98090a1a98090a1a0414031))).map Grid.toRows)
private def box17503_8_gram110_run8 : Option (Grid 11) := box17503_8_gram110_run8Rows.map Grid.ofRows
private theorem box17503_8_gram110_run8_eq : (box17503_8_gram110_run0.bind (run row17503Orientation.signs 7 0x90a1a98090a1a98090a1a0414031)) = box17503_8_gram110_run8 := by decide +kernel

private theorem box17503_8_gram110_run : box17503_8_gram108_right.bind (run row17503Orientation.signs 15 0x90a1a98090a1a98090a1a04140319184908384a1a98193814381a0818031) = box17503_8_gram110_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90a1a98090a1a98090a1a04140319184908384a1a98193814381a0818031 box17503_8_gram110_run0_eq (box17503_8_gram110_run8_eq)

private def box17503_8_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram110_run8 0 0 1 10 (59235188271882) false).map Grid.toRows)
private def box17503_8_gram110_left : Option (Grid 11) := box17503_8_gram110_leftRows.map Grid.ofRows
private theorem box17503_8_gram110_left_eq : splitChild? row17503Orientation.signs box17503_8_gram110_run8 0 0 1 10 (59235188271882) false = box17503_8_gram110_left := by decide +kernel

private def box17503_8_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram110_run8 0 0 1 10 (59235188271882) true).map Grid.toRows)
private def box17503_8_gram110_right : Option (Grid 11) := box17503_8_gram110_rightRows.map Grid.ofRows
private theorem box17503_8_gram110_right_eq : splitChild? row17503Orientation.signs box17503_8_gram110_run8 0 0 1 10 (59235188271882) true = box17503_8_gram110_right := by decide +kernel

private def box17503_8_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram110_left.bind (run row17503Orientation.signs 8 0x619464a9a69790a1a98090a1a04140314381918497a184a1a980))).map Grid.toRows)
private def box17503_8_gram111_run0 : Option (Grid 11) := box17503_8_gram111_run0Rows.map Grid.ofRows
private theorem box17503_8_gram111_run0_eq : (box17503_8_gram110_left.bind (run row17503Orientation.signs 8 0x619464a9a69790a1a98090a1a04140314381918497a184a1a980)) = box17503_8_gram111_run0 := by decide +kernel

private def box17503_8_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram111_run0.bind (run row17503Orientation.signs 5 0x619464a9a69790a1a980))).map Grid.toRows)
private def box17503_8_gram111_run8 : Option (Grid 11) := box17503_8_gram111_run8Rows.map Grid.ofRows
private theorem box17503_8_gram111_run8_eq : (box17503_8_gram111_run0.bind (run row17503Orientation.signs 5 0x619464a9a69790a1a980)) = box17503_8_gram111_run8 := by decide +kernel

private theorem box17503_8_gram111_run : box17503_8_gram110_left.bind (run row17503Orientation.signs 13 0x619464a9a69790a1a98090a1a04140314381918497a184a1a980) = box17503_8_gram111_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x619464a9a69790a1a98090a1a04140314381918497a184a1a980 box17503_8_gram111_run0_eq (box17503_8_gram111_run8_eq)

private def box17503_8_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram111_run8 0 0 8 10 (-185463671228635) false).map Grid.toRows)
private def box17503_8_gram111_left : Option (Grid 11) := box17503_8_gram111_leftRows.map Grid.ofRows
private theorem box17503_8_gram111_left_eq : splitChild? row17503Orientation.signs box17503_8_gram111_run8 0 0 8 10 (-185463671228635) false = box17503_8_gram111_left := by decide +kernel

private def box17503_8_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram111_run8 0 0 8 10 (-185463671228635) true).map Grid.toRows)
private def box17503_8_gram111_right : Option (Grid 11) := box17503_8_gram111_rightRows.map Grid.ofRows
private theorem box17503_8_gram111_right_eq : splitChild? row17503Orientation.signs box17503_8_gram111_run8 0 0 8 10 (-185463671228635) true = box17503_8_gram111_right := by decide +kernel

private def box17503_8_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram111_left.bind (run row17503Orientation.signs 8 0xa085506265a160a1a671512061a991a851a850a8a69797a6718387a1a081a980))).map Grid.toRows)
private def box17503_8_gram112_run0 : Option (Grid 11) := box17503_8_gram112_run0Rows.map Grid.ofRows
private theorem box17503_8_gram112_run0_eq : (box17503_8_gram111_left.bind (run row17503Orientation.signs 8 0xa085506265a160a1a671512061a991a851a850a8a69797a6718387a1a081a980)) = box17503_8_gram112_run0 := by decide +kernel

private def box17503_8_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram112_run0.bind (run row17503Orientation.signs 8 0xa085506265a160a1a671512061a991a8))).map Grid.toRows)
private def box17503_8_gram112_run8 : Option (Grid 11) := box17503_8_gram112_run8Rows.map Grid.ofRows
private theorem box17503_8_gram112_run8_eq : (box17503_8_gram112_run0.bind (run row17503Orientation.signs 8 0xa085506265a160a1a671512061a991a8)) = box17503_8_gram112_run8 := by decide +kernel

private theorem box17503_8_gram112_run : box17503_8_gram111_left.bind (run row17503Orientation.signs 16 0xa085506265a160a1a671512061a991a851a850a8a69797a6718387a1a081a980) = box17503_8_gram112_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa085506265a160a1a671512061a991a851a850a8a69797a6718387a1a081a980 box17503_8_gram112_run0_eq (box17503_8_gram112_run8_eq)

def box17503_8_gram112 : Tree 11 := .close 16 0xa085506265a160a1a671512061a991a851a850a8a69797a6718387a1a081a980
private theorem box17503_8_gram112_checked : box17503_8_gram112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram111_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram112_run (by decide +kernel)

private def box17503_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram111_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927672a1a25121a051a8512050a8a081))).map Grid.toRows)
private def box17503_8_gram113_run0 : Option (Grid 11) := box17503_8_gram113_run0Rows.map Grid.ofRows
private theorem box17503_8_gram113_run0_eq : (box17503_8_gram111_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927672a1a25121a051a8512050a8a081)) = box17503_8_gram113_run0 := by decide +kernel

private def box17503_8_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram113_run0.bind (run row17503Orientation.signs 5 0x218021308210321021a9))).map Grid.toRows)
private def box17503_8_gram113_run8 : Option (Grid 11) := box17503_8_gram113_run8Rows.map Grid.ofRows
private theorem box17503_8_gram113_run8_eq : (box17503_8_gram113_run0.bind (run row17503Orientation.signs 5 0x218021308210321021a9)) = box17503_8_gram113_run8 := by decide +kernel

private theorem box17503_8_gram113_run : box17503_8_gram111_right.bind (run row17503Orientation.signs 13 0x218021308210321021a9927672a1a25121a051a8512050a8a081) = box17503_8_gram113_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x218021308210321021a9927672a1a25121a051a8512050a8a081 box17503_8_gram113_run0_eq (box17503_8_gram113_run8_eq)

def box17503_8_gram113 : Tree 11 := .close 13 0x218021308210321021a9927672a1a25121a051a8512050a8a081
private theorem box17503_8_gram113_checked : box17503_8_gram113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram111_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram113_run (by decide +kernel)

def box17503_8_gram111 : Tree 11 := .split 13 0x619464a9a69790a1a98090a1a04140314381918497a184a1a980 8 10 (-185463671228635) box17503_8_gram112 box17503_8_gram113
private theorem box17503_8_gram111_checked : box17503_8_gram111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram110_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram111_run box17503_8_gram111_left_eq box17503_8_gram111_right_eq box17503_8_gram112_checked box17503_8_gram113_checked

private def box17503_8_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram110_right.bind (run row17503Orientation.signs 8 0x21a0a341a041403143819081918497a184a1a081a980))).map Grid.toRows)
private def box17503_8_gram114_run0 : Option (Grid 11) := box17503_8_gram114_run0Rows.map Grid.ofRows
private theorem box17503_8_gram114_run0_eq : (box17503_8_gram110_right.bind (run row17503Orientation.signs 8 0x21a0a341a041403143819081918497a184a1a081a980)) = box17503_8_gram114_run0 := by decide +kernel

private def box17503_8_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram114_run0.bind (run row17503Orientation.signs 3 0x21a0a341a041))).map Grid.toRows)
private def box17503_8_gram114_run8 : Option (Grid 11) := box17503_8_gram114_run8Rows.map Grid.ofRows
private theorem box17503_8_gram114_run8_eq : (box17503_8_gram114_run0.bind (run row17503Orientation.signs 3 0x21a0a341a041)) = box17503_8_gram114_run8 := by decide +kernel

private theorem box17503_8_gram114_run : box17503_8_gram110_right.bind (run row17503Orientation.signs 11 0x21a0a341a041403143819081918497a184a1a081a980) = box17503_8_gram114_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x21a0a341a041403143819081918497a184a1a081a980 box17503_8_gram114_run0_eq (box17503_8_gram114_run8_eq)

private def box17503_8_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram114_run8 0 0 8 10 (-185463671228635) false).map Grid.toRows)
private def box17503_8_gram114_left : Option (Grid 11) := box17503_8_gram114_leftRows.map Grid.ofRows
private theorem box17503_8_gram114_left_eq : splitChild? row17503Orientation.signs box17503_8_gram114_run8 0 0 8 10 (-185463671228635) false = box17503_8_gram114_left := by decide +kernel

private def box17503_8_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram114_run8 0 0 8 10 (-185463671228635) true).map Grid.toRows)
private def box17503_8_gram114_right : Option (Grid 11) := box17503_8_gram114_rightRows.map Grid.ofRows
private theorem box17503_8_gram114_right_eq : splitChild? row17503Orientation.signs box17503_8_gram114_run8 0 0 8 10 (-185463671228635) true = box17503_8_gram114_right := by decide +kernel

private def box17503_8_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram114_left.bind (run row17503Orientation.signs 8 0x42804296927682a597a192a172a1a27142a021a064a97296718387a184a192a140a1a081a980))).map Grid.toRows)
private def box17503_8_gram115_run0 : Option (Grid 11) := box17503_8_gram115_run0Rows.map Grid.ofRows
private theorem box17503_8_gram115_run0_eq : (box17503_8_gram114_left.bind (run row17503Orientation.signs 8 0x42804296927682a597a192a172a1a27142a021a064a97296718387a184a192a140a1a081a980)) = box17503_8_gram115_run0 := by decide +kernel

private def box17503_8_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram115_run0.bind (run row17503Orientation.signs 8 0x42804296927682a597a192a172a1a27142a021a064a9))).map Grid.toRows)
private def box17503_8_gram115_run8 : Option (Grid 11) := box17503_8_gram115_run8Rows.map Grid.ofRows
private theorem box17503_8_gram115_run8_eq : (box17503_8_gram115_run0.bind (run row17503Orientation.signs 8 0x42804296927682a597a192a172a1a27142a021a064a9)) = box17503_8_gram115_run8 := by decide +kernel

private def box17503_8_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram115_run8.bind (run row17503Orientation.signs 3 0x428042969276))).map Grid.toRows)
private def box17503_8_gram115_run16 : Option (Grid 11) := box17503_8_gram115_run16Rows.map Grid.ofRows
private theorem box17503_8_gram115_run16_eq : (box17503_8_gram115_run8.bind (run row17503Orientation.signs 3 0x428042969276)) = box17503_8_gram115_run16 := by decide +kernel

private theorem box17503_8_gram115_run : box17503_8_gram114_left.bind (run row17503Orientation.signs 19 0x42804296927682a597a192a172a1a27142a021a064a97296718387a184a192a140a1a081a980) = box17503_8_gram115_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x42804296927682a597a192a172a1a27142a021a064a97296718387a184a192a140a1a081a980 box17503_8_gram115_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x42804296927682a597a192a172a1a27142a021a064a9 box17503_8_gram115_run8_eq (box17503_8_gram115_run16_eq))

def box17503_8_gram115 : Tree 11 := .close 19 0x42804296927682a597a192a172a1a27142a021a064a97296718387a184a192a140a1a081a980
private theorem box17503_8_gram115_checked : box17503_8_gram115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram114_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram115_run (by decide +kernel)

private def box17503_8_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram114_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_8_gram116_run0 : Option (Grid 11) := box17503_8_gram116_run0Rows.map Grid.ofRows
private theorem box17503_8_gram116_run0_eq : (box17503_8_gram114_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_8_gram116_run0 := by decide +kernel

private theorem box17503_8_gram116_run : box17503_8_gram114_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_8_gram116_run0 :=
  box17503_8_gram116_run0_eq

private def box17503_8_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram116_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram116_left : Option (Grid 11) := box17503_8_gram116_leftRows.map Grid.ofRows
private theorem box17503_8_gram116_left_eq : splitChild? row17503Orientation.signs box17503_8_gram116_run0 0 0 1 8 (136899671002453) false = box17503_8_gram116_left := by decide +kernel

private def box17503_8_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram116_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram116_right : Option (Grid 11) := box17503_8_gram116_rightRows.map Grid.ofRows
private theorem box17503_8_gram116_right_eq : splitChild? row17503Orientation.signs box17503_8_gram116_run0 0 0 1 8 (136899671002453) true = box17503_8_gram116_right := by decide +kernel

private def box17503_8_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram116_left.bind (run row17503Orientation.signs 8 0x927692a172a1a2512180215051a850a85183a0818031))).map Grid.toRows)
private def box17503_8_gram117_run0 : Option (Grid 11) := box17503_8_gram117_run0Rows.map Grid.ofRows
private theorem box17503_8_gram117_run0_eq : (box17503_8_gram116_left.bind (run row17503Orientation.signs 8 0x927692a172a1a2512180215051a850a85183a0818031)) = box17503_8_gram117_run0 := by decide +kernel

private def box17503_8_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram117_run0.bind (run row17503Orientation.signs 3 0x927692a172a1))).map Grid.toRows)
private def box17503_8_gram117_run8 : Option (Grid 11) := box17503_8_gram117_run8Rows.map Grid.ofRows
private theorem box17503_8_gram117_run8_eq : (box17503_8_gram117_run0.bind (run row17503Orientation.signs 3 0x927692a172a1)) = box17503_8_gram117_run8 := by decide +kernel

private theorem box17503_8_gram117_run : box17503_8_gram116_left.bind (run row17503Orientation.signs 11 0x927692a172a1a2512180215051a850a85183a0818031) = box17503_8_gram117_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927692a172a1a2512180215051a850a85183a0818031 box17503_8_gram117_run0_eq (box17503_8_gram117_run8_eq)

def box17503_8_gram117 : Tree 11 := .close 11 0x927692a172a1a2512180215051a850a85183a0818031
private theorem box17503_8_gram117_checked : box17503_8_gram117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram116_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram117_run (by decide +kernel)

private def box17503_8_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram116_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a980512051a850a8718387a1a0818031))).map Grid.toRows)
private def box17503_8_gram118_run0 : Option (Grid 11) := box17503_8_gram118_run0Rows.map Grid.ofRows
private theorem box17503_8_gram118_run0_eq : (box17503_8_gram116_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a980512051a850a8718387a1a0818031)) = box17503_8_gram118_run0 := by decide +kernel

private def box17503_8_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram118_run0.bind (run row17503Orientation.signs 6 0x21a7729697a192a1a25121a0))).map Grid.toRows)
private def box17503_8_gram118_run8 : Option (Grid 11) := box17503_8_gram118_run8Rows.map Grid.ofRows
private theorem box17503_8_gram118_run8_eq : (box17503_8_gram118_run0.bind (run row17503Orientation.signs 6 0x21a7729697a192a1a25121a0)) = box17503_8_gram118_run8 := by decide +kernel

private theorem box17503_8_gram118_run : box17503_8_gram116_right.bind (run row17503Orientation.signs 14 0x21a7729697a192a1a25121a0a980512051a850a8718387a1a0818031) = box17503_8_gram118_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a7729697a192a1a25121a0a980512051a850a8718387a1a0818031 box17503_8_gram118_run0_eq (box17503_8_gram118_run8_eq)

def box17503_8_gram118 : Tree 11 := .close 14 0x21a7729697a192a1a25121a0a980512051a850a8718387a1a0818031
private theorem box17503_8_gram118_checked : box17503_8_gram118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram116_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram118_run (by decide +kernel)

def box17503_8_gram116 : Tree 11 := .split 1 0x53a8 1 8 (136899671002453) box17503_8_gram117 box17503_8_gram118
private theorem box17503_8_gram116_checked : box17503_8_gram116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram114_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram116_run box17503_8_gram116_left_eq box17503_8_gram116_right_eq box17503_8_gram117_checked box17503_8_gram118_checked

def box17503_8_gram114 : Tree 11 := .split 11 0x21a0a341a041403143819081918497a184a1a081a980 8 10 (-185463671228635) box17503_8_gram115 box17503_8_gram116
private theorem box17503_8_gram114_checked : box17503_8_gram114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram110_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram114_run box17503_8_gram114_left_eq box17503_8_gram114_right_eq box17503_8_gram115_checked box17503_8_gram116_checked

def box17503_8_gram110 : Tree 11 := .split 15 0x90a1a98090a1a98090a1a04140319184908384a1a98193814381a0818031 1 10 (59235188271882) box17503_8_gram111 box17503_8_gram114
private theorem box17503_8_gram110_checked : box17503_8_gram110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram108_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram110_run box17503_8_gram110_left_eq box17503_8_gram110_right_eq box17503_8_gram111_checked box17503_8_gram114_checked

def box17503_8_gram108 : Tree 11 := .split 2 0x918484a1 1 8 (124662301298082) box17503_8_gram109 box17503_8_gram110
private theorem box17503_8_gram108_checked : box17503_8_gram108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram107_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram108_run box17503_8_gram108_left_eq box17503_8_gram108_right_eq box17503_8_gram109_checked box17503_8_gram110_checked

private theorem box17503_8_gram119_run : box17503_8_gram107_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram107_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram107_right

private def box17503_8_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram107_right 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram119_left : Option (Grid 11) := box17503_8_gram119_leftRows.map Grid.ofRows
private theorem box17503_8_gram119_left_eq : splitChild? row17503Orientation.signs box17503_8_gram107_right 0 0 1 8 (124662301298082) false = box17503_8_gram119_left := by decide +kernel

private def box17503_8_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram107_right 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram119_right : Option (Grid 11) := box17503_8_gram119_rightRows.map Grid.ofRows
private theorem box17503_8_gram119_right_eq : splitChild? row17503Orientation.signs box17503_8_gram107_right 0 0 1 8 (124662301298082) true = box17503_8_gram119_right := by decide +kernel

private def box17503_8_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram119_left.bind (run row17503Orientation.signs 8 0x219821a772969276a2859182976292a182a172a1a980a280218082a5a28591849084a07382a170a1a381823184a0a310321070a8a081a04190412180408187318031))).map Grid.toRows)
private def box17503_8_gram120_run0 : Option (Grid 11) := box17503_8_gram120_run0Rows.map Grid.ofRows
private theorem box17503_8_gram120_run0_eq : (box17503_8_gram119_left.bind (run row17503Orientation.signs 8 0x219821a772969276a2859182976292a182a172a1a980a280218082a5a28591849084a07382a170a1a381823184a0a310321070a8a081a04190412180408187318031)) = box17503_8_gram120_run0 := by decide +kernel

private def box17503_8_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram120_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a2859182976292a182a172a1a980a280218082a5a28591849084a07382a170a1a381823184a0a3103210))).map Grid.toRows)
private def box17503_8_gram120_run8 : Option (Grid 11) := box17503_8_gram120_run8Rows.map Grid.ofRows
private theorem box17503_8_gram120_run8_eq : (box17503_8_gram120_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a2859182976292a182a172a1a980a280218082a5a28591849084a07382a170a1a381823184a0a3103210)) = box17503_8_gram120_run8 := by decide +kernel

private def box17503_8_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram120_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a2859182976292a182a172a1a980a280218082a5a28591849084))).map Grid.toRows)
private def box17503_8_gram120_run16 : Option (Grid 11) := box17503_8_gram120_run16Rows.map Grid.ofRows
private theorem box17503_8_gram120_run16_eq : (box17503_8_gram120_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a2859182976292a182a172a1a980a280218082a5a28591849084)) = box17503_8_gram120_run16 := by decide +kernel

private def box17503_8_gram120_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram120_run16.bind (run row17503Orientation.signs 8 0x219821a772969276a2859182976292a182a1))).map Grid.toRows)
private def box17503_8_gram120_run24 : Option (Grid 11) := box17503_8_gram120_run24Rows.map Grid.ofRows
private theorem box17503_8_gram120_run24_eq : (box17503_8_gram120_run16.bind (run row17503Orientation.signs 8 0x219821a772969276a2859182976292a182a1)) = box17503_8_gram120_run24 := by decide +kernel

private def box17503_8_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram120_run24.bind (run row17503Orientation.signs 1 0x2198))).map Grid.toRows)
private def box17503_8_gram120_run32 : Option (Grid 11) := box17503_8_gram120_run32Rows.map Grid.ofRows
private theorem box17503_8_gram120_run32_eq : (box17503_8_gram120_run24.bind (run row17503Orientation.signs 1 0x2198)) = box17503_8_gram120_run32 := by decide +kernel

private theorem box17503_8_gram120_run : box17503_8_gram119_left.bind (run row17503Orientation.signs 33 0x219821a772969276a2859182976292a182a172a1a980a280218082a5a28591849084a07382a170a1a381823184a0a310321070a8a081a04190412180408187318031) = box17503_8_gram120_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x219821a772969276a2859182976292a182a172a1a980a280218082a5a28591849084a07382a170a1a381823184a0a310321070a8a081a04190412180408187318031 box17503_8_gram120_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x219821a772969276a2859182976292a182a172a1a980a280218082a5a28591849084a07382a170a1a381823184a0a3103210 box17503_8_gram120_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x219821a772969276a2859182976292a182a172a1a980a280218082a5a28591849084 box17503_8_gram120_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x219821a772969276a2859182976292a182a1 box17503_8_gram120_run24_eq (box17503_8_gram120_run32_eq))))

def box17503_8_gram120 : Tree 11 := .close 33 0x219821a772969276a2859182976292a182a172a1a980a280218082a5a28591849084a07382a170a1a381823184a0a310321070a8a081a04190412180408187318031
private theorem box17503_8_gram120_checked : box17503_8_gram120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram119_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram120_run (by decide +kernel)

private def box17503_8_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram119_right.bind (run row17503Orientation.signs 8 0x518353a8a341a0414031438184a18031))).map Grid.toRows)
private def box17503_8_gram121_run0 : Option (Grid 11) := box17503_8_gram121_run0Rows.map Grid.ofRows
private theorem box17503_8_gram121_run0_eq : (box17503_8_gram119_right.bind (run row17503Orientation.signs 8 0x518353a8a341a0414031438184a18031)) = box17503_8_gram121_run0 := by decide +kernel

private theorem box17503_8_gram121_run : box17503_8_gram119_right.bind (run row17503Orientation.signs 8 0x518353a8a341a0414031438184a18031) = box17503_8_gram121_run0 :=
  box17503_8_gram121_run0_eq

private def box17503_8_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram121_run0 0 0 8 10 (-160217974637285) false).map Grid.toRows)
private def box17503_8_gram121_left : Option (Grid 11) := box17503_8_gram121_leftRows.map Grid.ofRows
private theorem box17503_8_gram121_left_eq : splitChild? row17503Orientation.signs box17503_8_gram121_run0 0 0 8 10 (-160217974637285) false = box17503_8_gram121_left := by decide +kernel

private def box17503_8_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram121_run0 0 0 8 10 (-160217974637285) true).map Grid.toRows)
private def box17503_8_gram121_right : Option (Grid 11) := box17503_8_gram121_rightRows.map Grid.ofRows
private theorem box17503_8_gram121_right_eq : splitChild? row17503Orientation.signs box17503_8_gram121_run0 0 0 8 10 (-160217974637285) true = box17503_8_gram121_right := by decide +kernel

private def box17503_8_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram121_left.bind (run row17503Orientation.signs 8 0x51a8518353a8a381a341908393814381918484a1))).map Grid.toRows)
private def box17503_8_gram122_run0 : Option (Grid 11) := box17503_8_gram122_run0Rows.map Grid.ofRows
private theorem box17503_8_gram122_run0_eq : (box17503_8_gram121_left.bind (run row17503Orientation.signs 8 0x51a8518353a8a381a341908393814381918484a1)) = box17503_8_gram122_run0 := by decide +kernel

private def box17503_8_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram122_run0.bind (run row17503Orientation.signs 2 0x51a85183))).map Grid.toRows)
private def box17503_8_gram122_run8 : Option (Grid 11) := box17503_8_gram122_run8Rows.map Grid.ofRows
private theorem box17503_8_gram122_run8_eq : (box17503_8_gram122_run0.bind (run row17503Orientation.signs 2 0x51a85183)) = box17503_8_gram122_run8 := by decide +kernel

private theorem box17503_8_gram122_run : box17503_8_gram121_left.bind (run row17503Orientation.signs 10 0x51a8518353a8a381a341908393814381918484a1) = box17503_8_gram122_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51a8518353a8a381a341908393814381918484a1 box17503_8_gram122_run0_eq (box17503_8_gram122_run8_eq)

private def box17503_8_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram122_run8 0 0 1 10 (59235188271882) false).map Grid.toRows)
private def box17503_8_gram122_left : Option (Grid 11) := box17503_8_gram122_leftRows.map Grid.ofRows
private theorem box17503_8_gram122_left_eq : splitChild? row17503Orientation.signs box17503_8_gram122_run8 0 0 1 10 (59235188271882) false = box17503_8_gram122_left := by decide +kernel

private def box17503_8_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram122_run8 0 0 1 10 (59235188271882) true).map Grid.toRows)
private def box17503_8_gram122_right : Option (Grid 11) := box17503_8_gram122_rightRows.map Grid.ofRows
private theorem box17503_8_gram122_right_eq : splitChild? row17503Orientation.signs box17503_8_gram122_run8 0 0 1 10 (59235188271882) true = box17503_8_gram122_right := by decide +kernel

private def box17503_8_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram122_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a1a251725121a0a98051a875a1a081a251))).map Grid.toRows)
private def box17503_8_gram123_run0 : Option (Grid 11) := box17503_8_gram123_run0Rows.map Grid.ofRows
private theorem box17503_8_gram123_run0_eq : (box17503_8_gram122_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a1a251725121a0a98051a875a1a081a251)) = box17503_8_gram123_run0 := by decide +kernel

private def box17503_8_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram123_run0.bind (run row17503Orientation.signs 7 0x218021308210321021a9927697a1))).map Grid.toRows)
private def box17503_8_gram123_run8 : Option (Grid 11) := box17503_8_gram123_run8Rows.map Grid.ofRows
private theorem box17503_8_gram123_run8_eq : (box17503_8_gram123_run0.bind (run row17503Orientation.signs 7 0x218021308210321021a9927697a1)) = box17503_8_gram123_run8 := by decide +kernel

private theorem box17503_8_gram123_run : box17503_8_gram122_left.bind (run row17503Orientation.signs 15 0x218021308210321021a9927697a1a251725121a0a98051a875a1a081a251) = box17503_8_gram123_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x218021308210321021a9927697a1a251725121a0a98051a875a1a081a251 box17503_8_gram123_run0_eq (box17503_8_gram123_run8_eq)

def box17503_8_gram123 : Tree 11 := .close 15 0x218021308210321021a9927697a1a251725121a0a98051a875a1a081a251
private theorem box17503_8_gram123_checked : box17503_8_gram123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram122_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram123_run (by decide +kernel)

private def box17503_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram122_right.bind (run row17503Orientation.signs 8 0xa291a2512180823021305120321021a9927682a597a1a251725121a0a98051a850a89184908475a184a190a1a981a081a251))).map Grid.toRows)
private def box17503_8_gram124_run0 : Option (Grid 11) := box17503_8_gram124_run0Rows.map Grid.ofRows
private theorem box17503_8_gram124_run0_eq : (box17503_8_gram122_right.bind (run row17503Orientation.signs 8 0xa291a2512180823021305120321021a9927682a597a1a251725121a0a98051a850a89184908475a184a190a1a981a081a251)) = box17503_8_gram124_run0 := by decide +kernel

private def box17503_8_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram124_run0.bind (run row17503Orientation.signs 8 0xa291a2512180823021305120321021a9927682a597a1a251725121a0a98051a850a8))).map Grid.toRows)
private def box17503_8_gram124_run8 : Option (Grid 11) := box17503_8_gram124_run8Rows.map Grid.ofRows
private theorem box17503_8_gram124_run8_eq : (box17503_8_gram124_run0.bind (run row17503Orientation.signs 8 0xa291a2512180823021305120321021a9927682a597a1a251725121a0a98051a850a8)) = box17503_8_gram124_run8 := by decide +kernel

private def box17503_8_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram124_run8.bind (run row17503Orientation.signs 8 0xa291a2512180823021305120321021a99276))).map Grid.toRows)
private def box17503_8_gram124_run16 : Option (Grid 11) := box17503_8_gram124_run16Rows.map Grid.ofRows
private theorem box17503_8_gram124_run16_eq : (box17503_8_gram124_run8.bind (run row17503Orientation.signs 8 0xa291a2512180823021305120321021a99276)) = box17503_8_gram124_run16 := by decide +kernel

private def box17503_8_gram124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram124_run16.bind (run row17503Orientation.signs 1 0xa291))).map Grid.toRows)
private def box17503_8_gram124_run24 : Option (Grid 11) := box17503_8_gram124_run24Rows.map Grid.ofRows
private theorem box17503_8_gram124_run24_eq : (box17503_8_gram124_run16.bind (run row17503Orientation.signs 1 0xa291)) = box17503_8_gram124_run24 := by decide +kernel

private theorem box17503_8_gram124_run : box17503_8_gram122_right.bind (run row17503Orientation.signs 25 0xa291a2512180823021305120321021a9927682a597a1a251725121a0a98051a850a89184908475a184a190a1a981a081a251) = box17503_8_gram124_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa291a2512180823021305120321021a9927682a597a1a251725121a0a98051a850a89184908475a184a190a1a981a081a251 box17503_8_gram124_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa291a2512180823021305120321021a9927682a597a1a251725121a0a98051a850a8 box17503_8_gram124_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa291a2512180823021305120321021a99276 box17503_8_gram124_run16_eq (box17503_8_gram124_run24_eq)))

def box17503_8_gram124 : Tree 11 := .close 25 0xa291a2512180823021305120321021a9927682a597a1a251725121a0a98051a850a89184908475a184a190a1a981a081a251
private theorem box17503_8_gram124_checked : box17503_8_gram124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram122_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram124_run (by decide +kernel)

def box17503_8_gram122 : Tree 11 := .split 10 0x51a8518353a8a381a341908393814381918484a1 1 10 (59235188271882) box17503_8_gram123 box17503_8_gram124
private theorem box17503_8_gram122_checked : box17503_8_gram122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram121_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram122_run box17503_8_gram122_left_eq box17503_8_gram122_right_eq box17503_8_gram123_checked box17503_8_gram124_checked

private def box17503_8_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram121_right.bind (run row17503Orientation.signs 8 0x7481518787a187a5908375a1938175a851a89184))).map Grid.toRows)
private def box17503_8_gram125_run0 : Option (Grid 11) := box17503_8_gram125_run0Rows.map Grid.ofRows
private theorem box17503_8_gram125_run0_eq : (box17503_8_gram121_right.bind (run row17503Orientation.signs 8 0x7481518787a187a5908375a1938175a851a89184)) = box17503_8_gram125_run0 := by decide +kernel

private def box17503_8_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram125_run0.bind (run row17503Orientation.signs 2 0x74815187))).map Grid.toRows)
private def box17503_8_gram125_run8 : Option (Grid 11) := box17503_8_gram125_run8Rows.map Grid.ofRows
private theorem box17503_8_gram125_run8_eq : (box17503_8_gram125_run0.bind (run row17503Orientation.signs 2 0x74815187)) = box17503_8_gram125_run8 := by decide +kernel

private theorem box17503_8_gram125_run : box17503_8_gram121_right.bind (run row17503Orientation.signs 10 0x7481518787a187a5908375a1938175a851a89184) = box17503_8_gram125_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x7481518787a187a5908375a1938175a851a89184 box17503_8_gram125_run0_eq (box17503_8_gram125_run8_eq)

private def box17503_8_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram125_run8 0 0 1 10 (59235188271882) false).map Grid.toRows)
private def box17503_8_gram125_left : Option (Grid 11) := box17503_8_gram125_leftRows.map Grid.ofRows
private theorem box17503_8_gram125_left_eq : splitChild? row17503Orientation.signs box17503_8_gram125_run8 0 0 1 10 (59235188271882) false = box17503_8_gram125_left := by decide +kernel

private def box17503_8_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram125_run8 0 0 1 10 (59235188271882) true).map Grid.toRows)
private def box17503_8_gram125_right : Option (Grid 11) := box17503_8_gram125_rightRows.map Grid.ofRows
private theorem box17503_8_gram125_right_eq : splitChild? row17503Orientation.signs box17503_8_gram125_run8 0 0 1 10 (59235188271882) true = box17503_8_gram125_right := by decide +kernel

private def box17503_8_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram125_left.bind (run row17503Orientation.signs 8 0x21a72187729682a572a5a28597a192a1a25182a021a0a98051a85187a28587a182a1a081a251))).map Grid.toRows)
private def box17503_8_gram126_run0 : Option (Grid 11) := box17503_8_gram126_run0Rows.map Grid.ofRows
private theorem box17503_8_gram126_run0_eq : (box17503_8_gram125_left.bind (run row17503Orientation.signs 8 0x21a72187729682a572a5a28597a192a1a25182a021a0a98051a85187a28587a182a1a081a251)) = box17503_8_gram126_run0 := by decide +kernel

private def box17503_8_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram126_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a572a5a28597a192a1a25182a021a0))).map Grid.toRows)
private def box17503_8_gram126_run8 : Option (Grid 11) := box17503_8_gram126_run8Rows.map Grid.ofRows
private theorem box17503_8_gram126_run8_eq : (box17503_8_gram126_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a572a5a28597a192a1a25182a021a0)) = box17503_8_gram126_run8 := by decide +kernel

private def box17503_8_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram126_run8.bind (run row17503Orientation.signs 3 0x21a721877296))).map Grid.toRows)
private def box17503_8_gram126_run16 : Option (Grid 11) := box17503_8_gram126_run16Rows.map Grid.ofRows
private theorem box17503_8_gram126_run16_eq : (box17503_8_gram126_run8.bind (run row17503Orientation.signs 3 0x21a721877296)) = box17503_8_gram126_run16 := by decide +kernel

private theorem box17503_8_gram126_run : box17503_8_gram125_left.bind (run row17503Orientation.signs 19 0x21a72187729682a572a5a28597a192a1a25182a021a0a98051a85187a28587a182a1a081a251) = box17503_8_gram126_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a72187729682a572a5a28597a192a1a25182a021a0a98051a85187a28587a182a1a081a251 box17503_8_gram126_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a72187729682a572a5a28597a192a1a25182a021a0 box17503_8_gram126_run8_eq (box17503_8_gram126_run16_eq))

def box17503_8_gram126 : Tree 11 := .close 19 0x21a72187729682a572a5a28597a192a1a25182a021a0a98051a85187a28587a182a1a081a251
private theorem box17503_8_gram126_checked : box17503_8_gram126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram125_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram126_run (by decide +kernel)

private def box17503_8_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram125_right.bind (run row17503Orientation.signs 8 0x3294938442938492439292a142a193813281a25142518231218021305120321021a94296927682a597a154a192a182a1a251725121a0a98051a850a864a7918475a184a174a1a081a251))).map Grid.toRows)
private def box17503_8_gram127_run0 : Option (Grid 11) := box17503_8_gram127_run0Rows.map Grid.ofRows
private theorem box17503_8_gram127_run0_eq : (box17503_8_gram125_right.bind (run row17503Orientation.signs 8 0x3294938442938492439292a142a193813281a25142518231218021305120321021a94296927682a597a154a192a182a1a251725121a0a98051a850a864a7918475a184a174a1a081a251)) = box17503_8_gram127_run0 := by decide +kernel

private def box17503_8_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram127_run0.bind (run row17503Orientation.signs 8 0x3294938442938492439292a142a193813281a25142518231218021305120321021a94296927682a597a154a192a182a1a251725121a0a98051a8))).map Grid.toRows)
private def box17503_8_gram127_run8 : Option (Grid 11) := box17503_8_gram127_run8Rows.map Grid.ofRows
private theorem box17503_8_gram127_run8_eq : (box17503_8_gram127_run0.bind (run row17503Orientation.signs 8 0x3294938442938492439292a142a193813281a25142518231218021305120321021a94296927682a597a154a192a182a1a251725121a0a98051a8)) = box17503_8_gram127_run8 := by decide +kernel

private def box17503_8_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram127_run8.bind (run row17503Orientation.signs 8 0x3294938442938492439292a142a193813281a25142518231218021305120321021a94296927682a597a1))).map Grid.toRows)
private def box17503_8_gram127_run16 : Option (Grid 11) := box17503_8_gram127_run16Rows.map Grid.ofRows
private theorem box17503_8_gram127_run16_eq : (box17503_8_gram127_run8.bind (run row17503Orientation.signs 8 0x3294938442938492439292a142a193813281a25142518231218021305120321021a94296927682a597a1)) = box17503_8_gram127_run16 := by decide +kernel

private def box17503_8_gram127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram127_run16.bind (run row17503Orientation.signs 8 0x3294938442938492439292a142a193813281a251425182312180))).map Grid.toRows)
private def box17503_8_gram127_run24 : Option (Grid 11) := box17503_8_gram127_run24Rows.map Grid.ofRows
private theorem box17503_8_gram127_run24_eq : (box17503_8_gram127_run16.bind (run row17503Orientation.signs 8 0x3294938442938492439292a142a193813281a251425182312180)) = box17503_8_gram127_run24 := by decide +kernel

private def box17503_8_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram127_run24.bind (run row17503Orientation.signs 5 0x32949384429384924392))).map Grid.toRows)
private def box17503_8_gram127_run32 : Option (Grid 11) := box17503_8_gram127_run32Rows.map Grid.ofRows
private theorem box17503_8_gram127_run32_eq : (box17503_8_gram127_run24.bind (run row17503Orientation.signs 5 0x32949384429384924392)) = box17503_8_gram127_run32 := by decide +kernel

private theorem box17503_8_gram127_run : box17503_8_gram125_right.bind (run row17503Orientation.signs 37 0x3294938442938492439292a142a193813281a25142518231218021305120321021a94296927682a597a154a192a182a1a251725121a0a98051a850a864a7918475a184a174a1a081a251) = box17503_8_gram127_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x3294938442938492439292a142a193813281a25142518231218021305120321021a94296927682a597a154a192a182a1a251725121a0a98051a850a864a7918475a184a174a1a081a251 box17503_8_gram127_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x3294938442938492439292a142a193813281a25142518231218021305120321021a94296927682a597a154a192a182a1a251725121a0a98051a8 box17503_8_gram127_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x3294938442938492439292a142a193813281a25142518231218021305120321021a94296927682a597a1 box17503_8_gram127_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x3294938442938492439292a142a193813281a251425182312180 box17503_8_gram127_run24_eq (box17503_8_gram127_run32_eq))))

def box17503_8_gram127 : Tree 11 := .close 37 0x3294938442938492439292a142a193813281a25142518231218021305120321021a94296927682a597a154a192a182a1a251725121a0a98051a850a864a7918475a184a174a1a081a251
private theorem box17503_8_gram127_checked : box17503_8_gram127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram125_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram127_run (by decide +kernel)

def box17503_8_gram125 : Tree 11 := .split 10 0x7481518787a187a5908375a1938175a851a89184 1 10 (59235188271882) box17503_8_gram126 box17503_8_gram127
private theorem box17503_8_gram125_checked : box17503_8_gram125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram121_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram125_run box17503_8_gram125_left_eq box17503_8_gram125_right_eq box17503_8_gram126_checked box17503_8_gram127_checked

def box17503_8_gram121 : Tree 11 := .split 8 0x518353a8a341a0414031438184a18031 8 10 (-160217974637285) box17503_8_gram122 box17503_8_gram125
private theorem box17503_8_gram121_checked : box17503_8_gram121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram119_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram121_run box17503_8_gram121_left_eq box17503_8_gram121_right_eq box17503_8_gram122_checked box17503_8_gram125_checked

def box17503_8_gram119 : Tree 11 := .split 0 0x0 1 8 (124662301298082) box17503_8_gram120 box17503_8_gram121
private theorem box17503_8_gram119_checked : box17503_8_gram119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram107_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram119_run box17503_8_gram119_left_eq box17503_8_gram119_right_eq box17503_8_gram120_checked box17503_8_gram121_checked

def box17503_8_gram107 : Tree 11 := .split 1 0x84a1 8 10 (-172840822932960) box17503_8_gram108 box17503_8_gram119
private theorem box17503_8_gram107_checked : box17503_8_gram107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram106_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram107_run box17503_8_gram107_left_eq box17503_8_gram107_right_eq box17503_8_gram108_checked box17503_8_gram119_checked

private def box17503_8_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram106_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_8_gram128_run0 : Option (Grid 11) := box17503_8_gram128_run0Rows.map Grid.ofRows
private theorem box17503_8_gram128_run0_eq : (box17503_8_gram106_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_8_gram128_run0 := by decide +kernel

private theorem box17503_8_gram128_run : box17503_8_gram106_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_8_gram128_run0 :=
  box17503_8_gram128_run0_eq

private def box17503_8_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram128_run0 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram128_left : Option (Grid 11) := box17503_8_gram128_leftRows.map Grid.ofRows
private theorem box17503_8_gram128_left_eq : splitChild? row17503Orientation.signs box17503_8_gram128_run0 0 0 8 10 (-172840822932960) false = box17503_8_gram128_left := by decide +kernel

private def box17503_8_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram128_run0 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram128_right : Option (Grid 11) := box17503_8_gram128_rightRows.map Grid.ofRows
private theorem box17503_8_gram128_right_eq : splitChild? row17503Orientation.signs box17503_8_gram128_run0 0 0 8 10 (-172840822932960) true = box17503_8_gram128_right := by decide +kernel

private def box17503_8_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram128_left.bind (run row17503Orientation.signs 2 0x91a884a1))).map Grid.toRows)
private def box17503_8_gram129_run0 : Option (Grid 11) := box17503_8_gram129_run0Rows.map Grid.ofRows
private theorem box17503_8_gram129_run0_eq : (box17503_8_gram128_left.bind (run row17503Orientation.signs 2 0x91a884a1)) = box17503_8_gram129_run0 := by decide +kernel

private theorem box17503_8_gram129_run : box17503_8_gram128_left.bind (run row17503Orientation.signs 2 0x91a884a1) = box17503_8_gram129_run0 :=
  box17503_8_gram129_run0_eq

private def box17503_8_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram129_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram129_left : Option (Grid 11) := box17503_8_gram129_leftRows.map Grid.ofRows
private theorem box17503_8_gram129_left_eq : splitChild? row17503Orientation.signs box17503_8_gram129_run0 0 0 1 8 (124662301298082) false = box17503_8_gram129_left := by decide +kernel

private def box17503_8_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram129_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram129_right : Option (Grid 11) := box17503_8_gram129_rightRows.map Grid.ofRows
private theorem box17503_8_gram129_right_eq : splitChild? row17503Orientation.signs box17503_8_gram129_run0 0 0 1 8 (124662301298082) true = box17503_8_gram129_right := by decide +kernel

private def box17503_8_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram129_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a18231a980218082a5a28590a18231a9803210a04190412180a08140818031))).map Grid.toRows)
private def box17503_8_gram130_run0 : Option (Grid 11) := box17503_8_gram130_run0Rows.map Grid.ofRows
private theorem box17503_8_gram130_run0_eq : (box17503_8_gram129_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a18231a980218082a5a28590a18231a9803210a04190412180a08140818031)) = box17503_8_gram130_run0 := by decide +kernel

private def box17503_8_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram130_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a18231a980218082a5a28590a18231))).map Grid.toRows)
private def box17503_8_gram130_run8 : Option (Grid 11) := box17503_8_gram130_run8Rows.map Grid.ofRows
private theorem box17503_8_gram130_run8_eq : (box17503_8_gram130_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a18231a980218082a5a28590a18231)) = box17503_8_gram130_run8 := by decide +kernel

private def box17503_8_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram130_run8.bind (run row17503Orientation.signs 7 0x21a921a772969276a28597a192a1))).map Grid.toRows)
private def box17503_8_gram130_run16 : Option (Grid 11) := box17503_8_gram130_run16Rows.map Grid.ofRows
private theorem box17503_8_gram130_run16_eq : (box17503_8_gram130_run8.bind (run row17503Orientation.signs 7 0x21a921a772969276a28597a192a1)) = box17503_8_gram130_run16 := by decide +kernel

private theorem box17503_8_gram130_run : box17503_8_gram129_left.bind (run row17503Orientation.signs 23 0x21a921a772969276a28597a192a172a18231a980218082a5a28590a18231a9803210a04190412180a08140818031) = box17503_8_gram130_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a921a772969276a28597a192a172a18231a980218082a5a28590a18231a9803210a04190412180a08140818031 box17503_8_gram130_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a921a772969276a28597a192a172a18231a980218082a5a28590a18231 box17503_8_gram130_run8_eq (box17503_8_gram130_run16_eq))

def box17503_8_gram130 : Tree 11 := .close 23 0x21a921a772969276a28597a192a172a18231a980218082a5a28590a18231a9803210a04190412180a08140818031
private theorem box17503_8_gram130_checked : box17503_8_gram130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram129_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram130_run (by decide +kernel)

private def box17503_8_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram129_right.bind (run row17503Orientation.signs 8 0x9081a041403190a14381a941a041403191a87483908387a184a193814381a0818031))).map Grid.toRows)
private def box17503_8_gram131_run0 : Option (Grid 11) := box17503_8_gram131_run0Rows.map Grid.ofRows
private theorem box17503_8_gram131_run0_eq : (box17503_8_gram129_right.bind (run row17503Orientation.signs 8 0x9081a041403190a14381a941a041403191a87483908387a184a193814381a0818031)) = box17503_8_gram131_run0 := by decide +kernel

private def box17503_8_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram131_run0.bind (run row17503Orientation.signs 8 0x9081a041403190a14381a941a041403191a8))).map Grid.toRows)
private def box17503_8_gram131_run8 : Option (Grid 11) := box17503_8_gram131_run8Rows.map Grid.ofRows
private theorem box17503_8_gram131_run8_eq : (box17503_8_gram131_run0.bind (run row17503Orientation.signs 8 0x9081a041403190a14381a941a041403191a8)) = box17503_8_gram131_run8 := by decide +kernel

private def box17503_8_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram131_run8.bind (run row17503Orientation.signs 1 0x9081))).map Grid.toRows)
private def box17503_8_gram131_run16 : Option (Grid 11) := box17503_8_gram131_run16Rows.map Grid.ofRows
private theorem box17503_8_gram131_run16_eq : (box17503_8_gram131_run8.bind (run row17503Orientation.signs 1 0x9081)) = box17503_8_gram131_run16 := by decide +kernel

private theorem box17503_8_gram131_run : box17503_8_gram129_right.bind (run row17503Orientation.signs 17 0x9081a041403190a14381a941a041403191a87483908387a184a193814381a0818031) = box17503_8_gram131_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9081a041403190a14381a941a041403191a87483908387a184a193814381a0818031 box17503_8_gram131_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9081a041403190a14381a941a041403191a8 box17503_8_gram131_run8_eq (box17503_8_gram131_run16_eq))

private def box17503_8_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram131_run16 0 0 1 10 (84480884863232) false).map Grid.toRows)
private def box17503_8_gram131_left : Option (Grid 11) := box17503_8_gram131_leftRows.map Grid.ofRows
private theorem box17503_8_gram131_left_eq : splitChild? row17503Orientation.signs box17503_8_gram131_run16 0 0 1 10 (84480884863232) false = box17503_8_gram131_left := by decide +kernel

private def box17503_8_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram131_run16 0 0 1 10 (84480884863232) true).map Grid.toRows)
private def box17503_8_gram131_right : Option (Grid 11) := box17503_8_gram131_rightRows.map Grid.ofRows
private theorem box17503_8_gram131_right_eq : splitChild? row17503Orientation.signs box17503_8_gram131_run16 0 0 1 10 (84480884863232) true = box17503_8_gram131_right := by decide +kernel

private def box17503_8_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram131_left.bind (run row17503Orientation.signs 8 0x42763210729692a172a121a0a980a041403164a797a174a14381a371718384a1))).map Grid.toRows)
private def box17503_8_gram132_run0 : Option (Grid 11) := box17503_8_gram132_run0Rows.map Grid.ofRows
private theorem box17503_8_gram132_run0_eq : (box17503_8_gram131_left.bind (run row17503Orientation.signs 8 0x42763210729692a172a121a0a980a041403164a797a174a14381a371718384a1)) = box17503_8_gram132_run0 := by decide +kernel

private def box17503_8_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram132_run0.bind (run row17503Orientation.signs 8 0x42763210729692a172a121a0a980a041))).map Grid.toRows)
private def box17503_8_gram132_run8 : Option (Grid 11) := box17503_8_gram132_run8Rows.map Grid.ofRows
private theorem box17503_8_gram132_run8_eq : (box17503_8_gram132_run0.bind (run row17503Orientation.signs 8 0x42763210729692a172a121a0a980a041)) = box17503_8_gram132_run8 := by decide +kernel

private theorem box17503_8_gram132_run : box17503_8_gram131_left.bind (run row17503Orientation.signs 16 0x42763210729692a172a121a0a980a041403164a797a174a14381a371718384a1) = box17503_8_gram132_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x42763210729692a172a121a0a980a041403164a797a174a14381a371718384a1 box17503_8_gram132_run0_eq (box17503_8_gram132_run8_eq)

private def box17503_8_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram132_run8 0 0 8 10 (-185463671228635) false).map Grid.toRows)
private def box17503_8_gram132_left : Option (Grid 11) := box17503_8_gram132_leftRows.map Grid.ofRows
private theorem box17503_8_gram132_left_eq : splitChild? row17503Orientation.signs box17503_8_gram132_run8 0 0 8 10 (-185463671228635) false = box17503_8_gram132_left := by decide +kernel

private def box17503_8_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram132_run8 0 0 8 10 (-185463671228635) true).map Grid.toRows)
private def box17503_8_gram132_right : Option (Grid 11) := box17503_8_gram132_rightRows.map Grid.ofRows
private theorem box17503_8_gram132_right_eq : splitChild? row17503Orientation.signs box17503_8_gram132_run8 0 0 8 10 (-185463671228635) true = box17503_8_gram132_right := by decide +kernel

private def box17503_8_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram132_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a091a87296718387a184a192a1a081a980))).map Grid.toRows)
private def box17503_8_gram133_run0 : Option (Grid 11) := box17503_8_gram133_run0Rows.map Grid.ofRows
private theorem box17503_8_gram133_run0_eq : (box17503_8_gram132_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a091a87296718387a184a192a1a081a980)) = box17503_8_gram133_run0 := by decide +kernel

private def box17503_8_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram133_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a0))).map Grid.toRows)
private def box17503_8_gram133_run8 : Option (Grid 11) := box17503_8_gram133_run8Rows.map Grid.ofRows
private theorem box17503_8_gram133_run8_eq : (box17503_8_gram133_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a0)) = box17503_8_gram133_run8 := by decide +kernel

private def box17503_8_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram133_run8.bind (run row17503Orientation.signs 4 0x21a72187729682a5))).map Grid.toRows)
private def box17503_8_gram133_run16 : Option (Grid 11) := box17503_8_gram133_run16Rows.map Grid.ofRows
private theorem box17503_8_gram133_run16_eq : (box17503_8_gram133_run8.bind (run row17503Orientation.signs 4 0x21a72187729682a5)) = box17503_8_gram133_run16 := by decide +kernel

private theorem box17503_8_gram133_run : box17503_8_gram132_left.bind (run row17503Orientation.signs 20 0x21a72187729682a5a285824397a192a14381a27142a021a091a87296718387a184a192a1a081a980) = box17503_8_gram133_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a72187729682a5a285824397a192a14381a27142a021a091a87296718387a184a192a1a081a980 box17503_8_gram133_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a72187729682a5a285824397a192a14381a27142a021a0 box17503_8_gram133_run8_eq (box17503_8_gram133_run16_eq))

def box17503_8_gram133 : Tree 11 := .close 20 0x21a72187729682a5a285824397a192a14381a27142a021a091a87296718387a184a192a1a081a980
private theorem box17503_8_gram133_checked : box17503_8_gram133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram132_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram133_run (by decide +kernel)

private def box17503_8_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram132_right.bind (run row17503Orientation.signs 5 0x53a8a38553a8a38553a8))).map Grid.toRows)
private def box17503_8_gram134_run0 : Option (Grid 11) := box17503_8_gram134_run0Rows.map Grid.ofRows
private theorem box17503_8_gram134_run0_eq : (box17503_8_gram132_right.bind (run row17503Orientation.signs 5 0x53a8a38553a8a38553a8)) = box17503_8_gram134_run0 := by decide +kernel

private theorem box17503_8_gram134_run : box17503_8_gram132_right.bind (run row17503Orientation.signs 5 0x53a8a38553a8a38553a8) = box17503_8_gram134_run0 :=
  box17503_8_gram134_run0_eq

private def box17503_8_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram134_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram134_left : Option (Grid 11) := box17503_8_gram134_leftRows.map Grid.ofRows
private theorem box17503_8_gram134_left_eq : splitChild? row17503Orientation.signs box17503_8_gram134_run0 0 0 1 8 (136899671002453) false = box17503_8_gram134_left := by decide +kernel

private def box17503_8_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram134_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram134_right : Option (Grid 11) := box17503_8_gram134_rightRows.map Grid.ofRows
private theorem box17503_8_gram134_right_eq : splitChild? row17503Orientation.signs box17503_8_gram134_run0 0 0 1 8 (136899671002453) true = box17503_8_gram134_right := by decide +kernel

private def box17503_8_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram134_left.bind (run row17503Orientation.signs 8 0x927692a172a1a251218051a851838031))).map Grid.toRows)
private def box17503_8_gram135_run0 : Option (Grid 11) := box17503_8_gram135_run0Rows.map Grid.ofRows
private theorem box17503_8_gram135_run0_eq : (box17503_8_gram134_left.bind (run row17503Orientation.signs 8 0x927692a172a1a251218051a851838031)) = box17503_8_gram135_run0 := by decide +kernel

private theorem box17503_8_gram135_run : box17503_8_gram134_left.bind (run row17503Orientation.signs 8 0x927692a172a1a251218051a851838031) = box17503_8_gram135_run0 :=
  box17503_8_gram135_run0_eq

def box17503_8_gram135 : Tree 11 := .close 8 0x927692a172a1a251218051a851838031
private theorem box17503_8_gram135_checked : box17503_8_gram135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram134_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram135_run (by decide +kernel)

private def box17503_8_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram134_right.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a021a0718387a184a140a14381a0818031))).map Grid.toRows)
private def box17503_8_gram136_run0 : Option (Grid 11) := box17503_8_gram136_run0Rows.map Grid.ofRows
private theorem box17503_8_gram136_run0_eq : (box17503_8_gram134_right.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a021a0718387a184a140a14381a0818031)) = box17503_8_gram136_run0 := by decide +kernel

private def box17503_8_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram136_run0.bind (run row17503Orientation.signs 7 0x21a77296a285824397a192a142a0))).map Grid.toRows)
private def box17503_8_gram136_run8 : Option (Grid 11) := box17503_8_gram136_run8Rows.map Grid.ofRows
private theorem box17503_8_gram136_run8_eq : (box17503_8_gram136_run0.bind (run row17503Orientation.signs 7 0x21a77296a285824397a192a142a0)) = box17503_8_gram136_run8 := by decide +kernel

private theorem box17503_8_gram136_run : box17503_8_gram134_right.bind (run row17503Orientation.signs 15 0x21a77296a285824397a192a142a021a0718387a184a140a14381a0818031) = box17503_8_gram136_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296a285824397a192a142a021a0718387a184a140a14381a0818031 box17503_8_gram136_run0_eq (box17503_8_gram136_run8_eq)

def box17503_8_gram136 : Tree 11 := .close 15 0x21a77296a285824397a192a142a021a0718387a184a140a14381a0818031
private theorem box17503_8_gram136_checked : box17503_8_gram136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram134_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram136_run (by decide +kernel)

def box17503_8_gram134 : Tree 11 := .split 5 0x53a8a38553a8a38553a8 1 8 (136899671002453) box17503_8_gram135 box17503_8_gram136
private theorem box17503_8_gram134_checked : box17503_8_gram134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram132_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram134_run box17503_8_gram134_left_eq box17503_8_gram134_right_eq box17503_8_gram135_checked box17503_8_gram136_checked

def box17503_8_gram132 : Tree 11 := .split 16 0x42763210729692a172a121a0a980a041403164a797a174a14381a371718384a1 8 10 (-185463671228635) box17503_8_gram133 box17503_8_gram134
private theorem box17503_8_gram132_checked : box17503_8_gram132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram131_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram132_run box17503_8_gram132_left_eq box17503_8_gram132_right_eq box17503_8_gram133_checked box17503_8_gram134_checked

private def box17503_8_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram131_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a2713210729697a192a121a0a98091a4718387a1a081))).map Grid.toRows)
private def box17503_8_gram137_run0 : Option (Grid 11) := box17503_8_gram137_run0Rows.map Grid.ofRows
private theorem box17503_8_gram137_run0_eq : (box17503_8_gram131_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a2713210729697a192a121a0a98091a4718387a1a081)) = box17503_8_gram137_run0 := by decide +kernel

private def box17503_8_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram137_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a27132107296))).map Grid.toRows)
private def box17503_8_gram137_run8 : Option (Grid 11) := box17503_8_gram137_run8Rows.map Grid.ofRows
private theorem box17503_8_gram137_run8_eq : (box17503_8_gram137_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a27132107296)) = box17503_8_gram137_run8 := by decide +kernel

private def box17503_8_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram137_run8.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_8_gram137_run16 : Option (Grid 11) := box17503_8_gram137_run16Rows.map Grid.ofRows
private theorem box17503_8_gram137_run16_eq : (box17503_8_gram137_run8.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_8_gram137_run16 := by decide +kernel

private theorem box17503_8_gram137_run : box17503_8_gram131_right.bind (run row17503Orientation.signs 18 0x21a77296a28592a18231218082a5a2713210729697a192a121a0a98091a4718387a1a081) = box17503_8_gram137_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a77296a28592a18231218082a5a2713210729697a192a121a0a98091a4718387a1a081 box17503_8_gram137_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a28592a18231218082a5a27132107296 box17503_8_gram137_run8_eq (box17503_8_gram137_run16_eq))

def box17503_8_gram137 : Tree 11 := .close 18 0x21a77296a28592a18231218082a5a2713210729697a192a121a0a98091a4718387a1a081
private theorem box17503_8_gram137_checked : box17503_8_gram137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram131_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram137_run (by decide +kernel)

def box17503_8_gram131 : Tree 11 := .split 17 0x9081a041403190a14381a941a041403191a87483908387a184a193814381a0818031 1 10 (84480884863232) box17503_8_gram132 box17503_8_gram137
private theorem box17503_8_gram131_checked : box17503_8_gram131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram129_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram131_run box17503_8_gram131_left_eq box17503_8_gram131_right_eq box17503_8_gram132_checked box17503_8_gram137_checked

def box17503_8_gram129 : Tree 11 := .split 2 0x91a884a1 1 8 (124662301298082) box17503_8_gram130 box17503_8_gram131
private theorem box17503_8_gram129_checked : box17503_8_gram129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram128_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram129_run box17503_8_gram129_left_eq box17503_8_gram129_right_eq box17503_8_gram130_checked box17503_8_gram131_checked

private theorem box17503_8_gram138_run : box17503_8_gram128_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram128_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram128_right

private def box17503_8_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram128_right 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram138_left : Option (Grid 11) := box17503_8_gram138_leftRows.map Grid.ofRows
private theorem box17503_8_gram138_left_eq : splitChild? row17503Orientation.signs box17503_8_gram128_right 0 0 1 8 (124662301298082) false = box17503_8_gram138_left := by decide +kernel

private def box17503_8_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram128_right 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram138_right : Option (Grid 11) := box17503_8_gram138_rightRows.map Grid.ofRows
private theorem box17503_8_gram138_right_eq : splitChild? row17503Orientation.signs box17503_8_gram128_right 0 0 1 8 (124662301298082) true = box17503_8_gram138_right := by decide +kernel

private def box17503_8_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram138_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a121a0a980a28590a4a08282a082a5a2859184823184a03210a081a041218040818031))).map Grid.toRows)
private def box17503_8_gram139_run0 : Option (Grid 11) := box17503_8_gram139_run0Rows.map Grid.ofRows
private theorem box17503_8_gram139_run0_eq : (box17503_8_gram138_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a121a0a980a28590a4a08282a082a5a2859184823184a03210a081a041218040818031)) = box17503_8_gram139_run0 := by decide +kernel

private def box17503_8_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram139_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a121a0a980a28590a4a08282a082a5a2859184))).map Grid.toRows)
private def box17503_8_gram139_run8 : Option (Grid 11) := box17503_8_gram139_run8Rows.map Grid.ofRows
private theorem box17503_8_gram139_run8_eq : (box17503_8_gram139_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a121a0a980a28590a4a08282a082a5a2859184)) = box17503_8_gram139_run8 := by decide +kernel

private def box17503_8_gram139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram139_run8.bind (run row17503Orientation.signs 6 0x9276976297a192a172a121a0))).map Grid.toRows)
private def box17503_8_gram139_run16 : Option (Grid 11) := box17503_8_gram139_run16Rows.map Grid.ofRows
private theorem box17503_8_gram139_run16_eq : (box17503_8_gram139_run8.bind (run row17503Orientation.signs 6 0x9276976297a192a172a121a0)) = box17503_8_gram139_run16 := by decide +kernel

private theorem box17503_8_gram139_run : box17503_8_gram138_left.bind (run row17503Orientation.signs 22 0x9276976297a192a172a121a0a980a28590a4a08282a082a5a2859184823184a03210a081a041218040818031) = box17503_8_gram139_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9276976297a192a172a121a0a980a28590a4a08282a082a5a2859184823184a03210a081a041218040818031 box17503_8_gram139_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9276976297a192a172a121a0a980a28590a4a08282a082a5a2859184 box17503_8_gram139_run8_eq (box17503_8_gram139_run16_eq))

def box17503_8_gram139 : Tree 11 := .close 22 0x9276976297a192a172a121a0a980a28590a4a08282a082a5a2859184823184a03210a081a041218040818031
private theorem box17503_8_gram139_checked : box17503_8_gram139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram138_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram139_run (by decide +kernel)

private def box17503_8_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram138_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_8_gram140_run0 : Option (Grid 11) := box17503_8_gram140_run0Rows.map Grid.ofRows
private theorem box17503_8_gram140_run0_eq : (box17503_8_gram138_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_8_gram140_run0 := by decide +kernel

private theorem box17503_8_gram140_run : box17503_8_gram138_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_8_gram140_run0 :=
  box17503_8_gram140_run0_eq

private def box17503_8_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram140_run0 0 0 1 10 (84480884863232) false).map Grid.toRows)
private def box17503_8_gram140_left : Option (Grid 11) := box17503_8_gram140_leftRows.map Grid.ofRows
private theorem box17503_8_gram140_left_eq : splitChild? row17503Orientation.signs box17503_8_gram140_run0 0 0 1 10 (84480884863232) false = box17503_8_gram140_left := by decide +kernel

private def box17503_8_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram140_run0 0 0 1 10 (84480884863232) true).map Grid.toRows)
private def box17503_8_gram140_right : Option (Grid 11) := box17503_8_gram140_rightRows.map Grid.ofRows
private theorem box17503_8_gram140_right_eq : splitChild? row17503Orientation.signs box17503_8_gram140_run0 0 0 1 10 (84480884863232) true = box17503_8_gram140_right := by decide +kernel

private def box17503_8_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram140_left.bind (run row17503Orientation.signs 4 0xa38590839381a371))).map Grid.toRows)
private def box17503_8_gram141_run0 : Option (Grid 11) := box17503_8_gram141_run0Rows.map Grid.ofRows
private theorem box17503_8_gram141_run0_eq : (box17503_8_gram140_left.bind (run row17503Orientation.signs 4 0xa38590839381a371)) = box17503_8_gram141_run0 := by decide +kernel

private theorem box17503_8_gram141_run : box17503_8_gram140_left.bind (run row17503Orientation.signs 4 0xa38590839381a371) = box17503_8_gram141_run0 :=
  box17503_8_gram141_run0_eq

private def box17503_8_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram141_run0 0 0 8 10 (-160217974637285) false).map Grid.toRows)
private def box17503_8_gram141_left : Option (Grid 11) := box17503_8_gram141_leftRows.map Grid.ofRows
private theorem box17503_8_gram141_left_eq : splitChild? row17503Orientation.signs box17503_8_gram141_run0 0 0 8 10 (-160217974637285) false = box17503_8_gram141_left := by decide +kernel

private def box17503_8_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram141_run0 0 0 8 10 (-160217974637285) true).map Grid.toRows)
private def box17503_8_gram141_right : Option (Grid 11) := box17503_8_gram141_rightRows.map Grid.ofRows
private theorem box17503_8_gram141_right_eq : splitChild? row17503Orientation.signs box17503_8_gram141_run0 0 0 8 10 (-160217974637285) true = box17503_8_gram141_right := by decide +kernel

private def box17503_8_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram141_left.bind (run row17503Orientation.signs 6 0xa041403153a84381918484a1))).map Grid.toRows)
private def box17503_8_gram142_run0 : Option (Grid 11) := box17503_8_gram142_run0Rows.map Grid.ofRows
private theorem box17503_8_gram142_run0_eq : (box17503_8_gram141_left.bind (run row17503Orientation.signs 6 0xa041403153a84381918484a1)) = box17503_8_gram142_run0 := by decide +kernel

private theorem box17503_8_gram142_run : box17503_8_gram141_left.bind (run row17503Orientation.signs 6 0xa041403153a84381918484a1) = box17503_8_gram142_run0 :=
  box17503_8_gram142_run0_eq

private def box17503_8_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram142_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram142_left : Option (Grid 11) := box17503_8_gram142_leftRows.map Grid.ofRows
private theorem box17503_8_gram142_left_eq : splitChild? row17503Orientation.signs box17503_8_gram142_run0 0 0 1 8 (136899671002453) false = box17503_8_gram142_left := by decide +kernel

private def box17503_8_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram142_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram142_right : Option (Grid 11) := box17503_8_gram142_rightRows.map Grid.ofRows
private theorem box17503_8_gram142_right_eq : splitChild? row17503Orientation.signs box17503_8_gram142_run0 0 0 1 8 (136899671002453) true = box17503_8_gram142_right := by decide +kernel

private def box17503_8_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram142_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a9802180215051a850a8518390a1a981a0818031))).map Grid.toRows)
private def box17503_8_gram143_run0 : Option (Grid 11) := box17503_8_gram143_run0Rows.map Grid.ofRows
private theorem box17503_8_gram143_run0_eq : (box17503_8_gram142_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a9802180215051a850a8518390a1a981a0818031)) = box17503_8_gram143_run0 := by decide +kernel

private def box17503_8_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram143_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a251a9802180))).map Grid.toRows)
private def box17503_8_gram143_run8 : Option (Grid 11) := box17503_8_gram143_run8Rows.map Grid.ofRows
private theorem box17503_8_gram143_run8_eq : (box17503_8_gram143_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a251a9802180)) = box17503_8_gram143_run8 := by decide +kernel

private theorem box17503_8_gram143_run : box17503_8_gram142_left.bind (run row17503Orientation.signs 15 0x927697a192a172a1a251a9802180215051a850a8518390a1a981a0818031) = box17503_8_gram143_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a251a9802180215051a850a8518390a1a981a0818031 box17503_8_gram143_run0_eq (box17503_8_gram143_run8_eq)

def box17503_8_gram143 : Tree 11 := .close 15 0x927697a192a172a1a251a9802180215051a850a8518390a1a981a0818031
private theorem box17503_8_gram143_checked : box17503_8_gram143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram142_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram143_run (by decide +kernel)

private def box17503_8_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram142_right.bind (run row17503Orientation.signs 8 0xa271a2512180512021a97296927697a192a172a1a25121a0a980512051a850a8718387a190a1a981a0818031))).map Grid.toRows)
private def box17503_8_gram144_run0 : Option (Grid 11) := box17503_8_gram144_run0Rows.map Grid.ofRows
private theorem box17503_8_gram144_run0_eq : (box17503_8_gram142_right.bind (run row17503Orientation.signs 8 0xa271a2512180512021a97296927697a192a172a1a25121a0a980512051a850a8718387a190a1a981a0818031)) = box17503_8_gram144_run0 := by decide +kernel

private def box17503_8_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram144_run0.bind (run row17503Orientation.signs 8 0xa271a2512180512021a97296927697a192a172a1a25121a0a9805120))).map Grid.toRows)
private def box17503_8_gram144_run8 : Option (Grid 11) := box17503_8_gram144_run8Rows.map Grid.ofRows
private theorem box17503_8_gram144_run8_eq : (box17503_8_gram144_run0.bind (run row17503Orientation.signs 8 0xa271a2512180512021a97296927697a192a172a1a25121a0a9805120)) = box17503_8_gram144_run8 := by decide +kernel

private def box17503_8_gram144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram144_run8.bind (run row17503Orientation.signs 6 0xa271a2512180512021a97296))).map Grid.toRows)
private def box17503_8_gram144_run16 : Option (Grid 11) := box17503_8_gram144_run16Rows.map Grid.ofRows
private theorem box17503_8_gram144_run16_eq : (box17503_8_gram144_run8.bind (run row17503Orientation.signs 6 0xa271a2512180512021a97296)) = box17503_8_gram144_run16 := by decide +kernel

private theorem box17503_8_gram144_run : box17503_8_gram142_right.bind (run row17503Orientation.signs 22 0xa271a2512180512021a97296927697a192a172a1a25121a0a980512051a850a8718387a190a1a981a0818031) = box17503_8_gram144_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa271a2512180512021a97296927697a192a172a1a25121a0a980512051a850a8718387a190a1a981a0818031 box17503_8_gram144_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa271a2512180512021a97296927697a192a172a1a25121a0a9805120 box17503_8_gram144_run8_eq (box17503_8_gram144_run16_eq))

def box17503_8_gram144 : Tree 11 := .close 22 0xa271a2512180512021a97296927697a192a172a1a25121a0a980512051a850a8718387a190a1a981a0818031
private theorem box17503_8_gram144_checked : box17503_8_gram144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram142_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram144_run (by decide +kernel)

def box17503_8_gram142 : Tree 11 := .split 6 0xa041403153a84381918484a1 1 8 (136899671002453) box17503_8_gram143 box17503_8_gram144
private theorem box17503_8_gram142_checked : box17503_8_gram142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram141_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram142_run box17503_8_gram142_left_eq box17503_8_gram142_right_eq box17503_8_gram143_checked box17503_8_gram144_checked

private def box17503_8_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram141_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a12130321032a8927682a5a28582a0a251725121a097a175a1a251a98051a8518390839381a081a03153a8918484a1a381))).map Grid.toRows)
private def box17503_8_gram145_run0 : Option (Grid 11) := box17503_8_gram145_run0Rows.map Grid.ofRows
private theorem box17503_8_gram145_run0_eq : (box17503_8_gram141_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a12130321032a8927682a5a28582a0a251725121a097a175a1a251a98051a8518390839381a081a03153a8918484a1a381)) = box17503_8_gram145_run0 := by decide +kernel

private def box17503_8_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram145_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a12130321032a8927682a5a28582a0a251725121a097a175a1a251a98051a85183))).map Grid.toRows)
private def box17503_8_gram145_run8 : Option (Grid 11) := box17503_8_gram145_run8Rows.map Grid.ofRows
private theorem box17503_8_gram145_run8_eq : (box17503_8_gram145_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a12130321032a8927682a5a28582a0a251725121a097a175a1a251a98051a85183)) = box17503_8_gram145_run8 := by decide +kernel

private def box17503_8_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram145_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a12130321032a8927682a5a28582a0a251))).map Grid.toRows)
private def box17503_8_gram145_run16 : Option (Grid 11) := box17503_8_gram145_run16Rows.map Grid.ofRows
private theorem box17503_8_gram145_run16_eq : (box17503_8_gram145_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a12130321032a8927682a5a28582a0a251)) = box17503_8_gram145_run16 := by decide +kernel

private def box17503_8_gram145_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram145_run16.bind (run row17503Orientation.signs 7 0x21a7219772969276976292a172a1))).map Grid.toRows)
private def box17503_8_gram145_run24 : Option (Grid 11) := box17503_8_gram145_run24Rows.map Grid.ofRows
private theorem box17503_8_gram145_run24_eq : (box17503_8_gram145_run16.bind (run row17503Orientation.signs 7 0x21a7219772969276976292a172a1)) = box17503_8_gram145_run24 := by decide +kernel

private theorem box17503_8_gram145_run : box17503_8_gram141_right.bind (run row17503Orientation.signs 31 0x21a7219772969276976292a172a12130321032a8927682a5a28582a0a251725121a097a175a1a251a98051a8518390839381a081a03153a8918484a1a381) = box17503_8_gram145_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21a7219772969276976292a172a12130321032a8927682a5a28582a0a251725121a097a175a1a251a98051a8518390839381a081a03153a8918484a1a381 box17503_8_gram145_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276976292a172a12130321032a8927682a5a28582a0a251725121a097a175a1a251a98051a85183 box17503_8_gram145_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276976292a172a12130321032a8927682a5a28582a0a251 box17503_8_gram145_run16_eq (box17503_8_gram145_run24_eq)))

def box17503_8_gram145 : Tree 11 := .close 31 0x21a7219772969276976292a172a12130321032a8927682a5a28582a0a251725121a097a175a1a251a98051a8518390839381a081a03153a8918484a1a381
private theorem box17503_8_gram145_checked : box17503_8_gram145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram141_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram145_run (by decide +kernel)

def box17503_8_gram141 : Tree 11 := .split 4 0xa38590839381a371 8 10 (-160217974637285) box17503_8_gram142 box17503_8_gram145
private theorem box17503_8_gram141_checked : box17503_8_gram141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram140_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram141_run box17503_8_gram141_left_eq box17503_8_gram141_right_eq box17503_8_gram142_checked box17503_8_gram145_checked

private def box17503_8_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram140_right.bind (run row17503Orientation.signs 4 0x9083938191a891a4))).map Grid.toRows)
private def box17503_8_gram146_run0 : Option (Grid 11) := box17503_8_gram146_run0Rows.map Grid.ofRows
private theorem box17503_8_gram146_run0_eq : (box17503_8_gram140_right.bind (run row17503Orientation.signs 4 0x9083938191a891a4)) = box17503_8_gram146_run0 := by decide +kernel

private theorem box17503_8_gram146_run : box17503_8_gram140_right.bind (run row17503Orientation.signs 4 0x9083938191a891a4) = box17503_8_gram146_run0 :=
  box17503_8_gram146_run0_eq

private def box17503_8_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram146_run0 0 0 8 10 (-160217974637285) false).map Grid.toRows)
private def box17503_8_gram146_left : Option (Grid 11) := box17503_8_gram146_leftRows.map Grid.ofRows
private theorem box17503_8_gram146_left_eq : splitChild? row17503Orientation.signs box17503_8_gram146_run0 0 0 8 10 (-160217974637285) false = box17503_8_gram146_left := by decide +kernel

private def box17503_8_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram146_run0 0 0 8 10 (-160217974637285) true).map Grid.toRows)
private def box17503_8_gram146_right : Option (Grid 11) := box17503_8_gram146_rightRows.map Grid.ofRows
private theorem box17503_8_gram146_right_eq : splitChild? row17503Orientation.signs box17503_8_gram146_run0 0 0 8 10 (-160217974637285) true = box17503_8_gram146_right := by decide +kernel

private def box17503_8_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram146_left.bind (run row17503Orientation.signs 8 0x90a1a0414031a3854381a94153a891a884a1a081))).map Grid.toRows)
private def box17503_8_gram147_run0 : Option (Grid 11) := box17503_8_gram147_run0Rows.map Grid.ofRows
private theorem box17503_8_gram147_run0_eq : (box17503_8_gram146_left.bind (run row17503Orientation.signs 8 0x90a1a0414031a3854381a94153a891a884a1a081)) = box17503_8_gram147_run0 := by decide +kernel

private def box17503_8_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram147_run0.bind (run row17503Orientation.signs 2 0x90a1a041))).map Grid.toRows)
private def box17503_8_gram147_run8 : Option (Grid 11) := box17503_8_gram147_run8Rows.map Grid.ofRows
private theorem box17503_8_gram147_run8_eq : (box17503_8_gram147_run0.bind (run row17503Orientation.signs 2 0x90a1a041)) = box17503_8_gram147_run8 := by decide +kernel

private theorem box17503_8_gram147_run : box17503_8_gram146_left.bind (run row17503Orientation.signs 10 0x90a1a0414031a3854381a94153a891a884a1a081) = box17503_8_gram147_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x90a1a0414031a3854381a94153a891a884a1a081 box17503_8_gram147_run0_eq (box17503_8_gram147_run8_eq)

private def box17503_8_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram147_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram147_left : Option (Grid 11) := box17503_8_gram147_leftRows.map Grid.ofRows
private theorem box17503_8_gram147_left_eq : splitChild? row17503Orientation.signs box17503_8_gram147_run8 0 0 1 8 (136899671002453) false = box17503_8_gram147_left := by decide +kernel

private def box17503_8_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram147_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram147_right : Option (Grid 11) := box17503_8_gram147_rightRows.map Grid.ofRows
private theorem box17503_8_gram147_right_eq : splitChild? row17503Orientation.signs box17503_8_gram147_run8 0 0 1 8 (136899671002453) true = box17503_8_gram147_right := by decide +kernel

private def box17503_8_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram147_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a592a172a1a2518231a9802180321051a8518397a1a08121a053a87183a08387a1a381a08190818031))).map Grid.toRows)
private def box17503_8_gram148_run0 : Option (Grid 11) := box17503_8_gram148_run0Rows.map Grid.ofRows
private theorem box17503_8_gram148_run0_eq : (box17503_8_gram147_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a592a172a1a2518231a9802180321051a8518397a1a08121a053a87183a08387a1a381a08190818031)) = box17503_8_gram148_run0 := by decide +kernel

private def box17503_8_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram148_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a592a172a1a2518231a9802180321051a8518397a1a08121a0))).map Grid.toRows)
private def box17503_8_gram148_run8 : Option (Grid 11) := box17503_8_gram148_run8Rows.map Grid.ofRows
private theorem box17503_8_gram148_run8_eq : (box17503_8_gram148_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a592a172a1a2518231a9802180321051a8518397a1a08121a0)) = box17503_8_gram148_run8 := by decide +kernel

private def box17503_8_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram148_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a592a172a1a2518231))).map Grid.toRows)
private def box17503_8_gram148_run16 : Option (Grid 11) := box17503_8_gram148_run16Rows.map Grid.ofRows
private theorem box17503_8_gram148_run16_eq : (box17503_8_gram148_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a592a172a1a2518231)) = box17503_8_gram148_run16 := by decide +kernel

private def box17503_8_gram148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram148_run16.bind (run row17503Orientation.signs 1 0x2198))).map Grid.toRows)
private def box17503_8_gram148_run24 : Option (Grid 11) := box17503_8_gram148_run24Rows.map Grid.ofRows
private theorem box17503_8_gram148_run24_eq : (box17503_8_gram148_run16.bind (run row17503Orientation.signs 1 0x2198)) = box17503_8_gram148_run24 := by decide +kernel

private theorem box17503_8_gram148_run : box17503_8_gram147_left.bind (run row17503Orientation.signs 25 0x219821a77296927682a592a172a1a2518231a9802180321051a8518397a1a08121a053a87183a08387a1a381a08190818031) = box17503_8_gram148_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x219821a77296927682a592a172a1a2518231a9802180321051a8518397a1a08121a053a87183a08387a1a381a08190818031 box17503_8_gram148_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x219821a77296927682a592a172a1a2518231a9802180321051a8518397a1a08121a0 box17503_8_gram148_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x219821a77296927682a592a172a1a2518231 box17503_8_gram148_run16_eq (box17503_8_gram148_run24_eq)))

def box17503_8_gram148 : Tree 11 := .close 25 0x219821a77296927682a592a172a1a2518231a9802180321051a8518397a1a08121a053a87183a08387a1a381a08190818031
private theorem box17503_8_gram148_checked : box17503_8_gram148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram147_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram148_run (by decide +kernel)

private def box17503_8_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram147_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231a9802180321097a121a0718387a1a08190818031))).map Grid.toRows)
private def box17503_8_gram149_run0 : Option (Grid 11) := box17503_8_gram149_run0Rows.map Grid.ofRows
private theorem box17503_8_gram149_run0_eq : (box17503_8_gram147_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231a9802180321097a121a0718387a1a08190818031)) = box17503_8_gram149_run0 := by decide +kernel

private def box17503_8_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram149_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a18231a9802180))).map Grid.toRows)
private def box17503_8_gram149_run8 : Option (Grid 11) := box17503_8_gram149_run8Rows.map Grid.ofRows
private theorem box17503_8_gram149_run8_eq : (box17503_8_gram149_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a18231a9802180)) = box17503_8_gram149_run8 := by decide +kernel

private theorem box17503_8_gram149_run : box17503_8_gram147_right.bind (run row17503Orientation.signs 15 0x21a77296a28592a18231a9802180321097a121a0718387a1a08190818031) = box17503_8_gram149_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296a28592a18231a9802180321097a121a0718387a1a08190818031 box17503_8_gram149_run0_eq (box17503_8_gram149_run8_eq)

def box17503_8_gram149 : Tree 11 := .close 15 0x21a77296a28592a18231a9802180321097a121a0718387a1a08190818031
private theorem box17503_8_gram149_checked : box17503_8_gram149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram147_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram149_run (by decide +kernel)

def box17503_8_gram147 : Tree 11 := .split 10 0x90a1a0414031a3854381a94153a891a884a1a081 1 8 (136899671002453) box17503_8_gram148 box17503_8_gram149
private theorem box17503_8_gram147_checked : box17503_8_gram147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram146_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram147_run box17503_8_gram147_left_eq box17503_8_gram147_right_eq box17503_8_gram148_checked box17503_8_gram149_checked

private def box17503_8_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram146_right.bind (run row17503Orientation.signs 5 0x53a8a385a041408184a1))).map Grid.toRows)
private def box17503_8_gram150_run0 : Option (Grid 11) := box17503_8_gram150_run0Rows.map Grid.ofRows
private theorem box17503_8_gram150_run0_eq : (box17503_8_gram146_right.bind (run row17503Orientation.signs 5 0x53a8a385a041408184a1)) = box17503_8_gram150_run0 := by decide +kernel

private theorem box17503_8_gram150_run : box17503_8_gram146_right.bind (run row17503Orientation.signs 5 0x53a8a385a041408184a1) = box17503_8_gram150_run0 :=
  box17503_8_gram150_run0_eq

private def box17503_8_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram150_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram150_left : Option (Grid 11) := box17503_8_gram150_leftRows.map Grid.ofRows
private theorem box17503_8_gram150_left_eq : splitChild? row17503Orientation.signs box17503_8_gram150_run0 0 0 1 8 (136899671002453) false = box17503_8_gram150_left := by decide +kernel

private def box17503_8_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram150_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram150_right : Option (Grid 11) := box17503_8_gram150_rightRows.map Grid.ofRows
private theorem box17503_8_gram150_right_eq : splitChild? row17503Orientation.signs box17503_8_gram150_run0 0 0 1 8 (136899671002453) true = box17503_8_gram150_right := by decide +kernel

private def box17503_8_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram150_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a8518390a1a981a0818031))).map Grid.toRows)
private def box17503_8_gram151_run0 : Option (Grid 11) := box17503_8_gram151_run0Rows.map Grid.ofRows
private theorem box17503_8_gram151_run0_eq : (box17503_8_gram150_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a8518390a1a981a0818031)) = box17503_8_gram151_run0 := by decide +kernel

private def box17503_8_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram151_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180))).map Grid.toRows)
private def box17503_8_gram151_run8 : Option (Grid 11) := box17503_8_gram151_run8Rows.map Grid.ofRows
private theorem box17503_8_gram151_run8_eq : (box17503_8_gram151_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180)) = box17503_8_gram151_run8 := by decide +kernel

private def box17503_8_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram151_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_8_gram151_run16 : Option (Grid 11) := box17503_8_gram151_run16Rows.map Grid.ofRows
private theorem box17503_8_gram151_run16_eq : (box17503_8_gram151_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_8_gram151_run16 := by decide +kernel

private theorem box17503_8_gram151_run : box17503_8_gram150_left.bind (run row17503Orientation.signs 17 0x21a77296a28597a192a1a25182a0a9802180215051a850a8518390a1a981a0818031) = box17503_8_gram151_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a28597a192a1a25182a0a9802180215051a850a8518390a1a981a0818031 box17503_8_gram151_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28597a192a1a25182a0a9802180 box17503_8_gram151_run8_eq (box17503_8_gram151_run16_eq))

def box17503_8_gram151 : Tree 11 := .close 17 0x21a77296a28597a192a1a25182a0a9802180215051a850a8518390a1a981a0818031
private theorem box17503_8_gram151_checked : box17503_8_gram151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram150_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram151_run (by decide +kernel)

private def box17503_8_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram150_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a9802130321032a882a5a285718387a182a021a090a1a981a381a0818031))).map Grid.toRows)
private def box17503_8_gram152_run0 : Option (Grid 11) := box17503_8_gram152_run0Rows.map Grid.ofRows
private theorem box17503_8_gram152_run0_eq : (box17503_8_gram150_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a9802130321032a882a5a285718387a182a021a090a1a981a381a0818031)) = box17503_8_gram152_run0 := by decide +kernel

private def box17503_8_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram152_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a9802130321032a882a5a2857183))).map Grid.toRows)
private def box17503_8_gram152_run8 : Option (Grid 11) := box17503_8_gram152_run8Rows.map Grid.ofRows
private theorem box17503_8_gram152_run8_eq : (box17503_8_gram152_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a9802130321032a882a5a2857183)) = box17503_8_gram152_run8 := by decide +kernel

private def box17503_8_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram152_run8.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_8_gram152_run16 : Option (Grid 11) := box17503_8_gram152_run16Rows.map Grid.ofRows
private theorem box17503_8_gram152_run16_eq : (box17503_8_gram152_run8.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_8_gram152_run16 := by decide +kernel

private theorem box17503_8_gram152_run : box17503_8_gram150_right.bind (run row17503Orientation.signs 19 0x927697a192a172a1a9802130321032a882a5a285718387a182a021a090a1a981a381a0818031) = box17503_8_gram152_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x927697a192a172a1a9802130321032a882a5a285718387a182a021a090a1a981a381a0818031 box17503_8_gram152_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x927697a192a172a1a9802130321032a882a5a2857183 box17503_8_gram152_run8_eq (box17503_8_gram152_run16_eq))

def box17503_8_gram152 : Tree 11 := .close 19 0x927697a192a172a1a9802130321032a882a5a285718387a182a021a090a1a981a381a0818031
private theorem box17503_8_gram152_checked : box17503_8_gram152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram150_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram152_run (by decide +kernel)

def box17503_8_gram150 : Tree 11 := .split 5 0x53a8a385a041408184a1 1 8 (136899671002453) box17503_8_gram151 box17503_8_gram152
private theorem box17503_8_gram150_checked : box17503_8_gram150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram146_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram150_run box17503_8_gram150_left_eq box17503_8_gram150_right_eq box17503_8_gram151_checked box17503_8_gram152_checked

def box17503_8_gram146 : Tree 11 := .split 4 0x9083938191a891a4 8 10 (-160217974637285) box17503_8_gram147 box17503_8_gram150
private theorem box17503_8_gram146_checked : box17503_8_gram146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram140_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram146_run box17503_8_gram146_left_eq box17503_8_gram146_right_eq box17503_8_gram147_checked box17503_8_gram150_checked

def box17503_8_gram140 : Tree 11 := .split 1 0x8031 1 10 (84480884863232) box17503_8_gram141 box17503_8_gram146
private theorem box17503_8_gram140_checked : box17503_8_gram140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram138_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram140_run box17503_8_gram140_left_eq box17503_8_gram140_right_eq box17503_8_gram141_checked box17503_8_gram146_checked

def box17503_8_gram138 : Tree 11 := .split 0 0x0 1 8 (124662301298082) box17503_8_gram139 box17503_8_gram140
private theorem box17503_8_gram138_checked : box17503_8_gram138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram128_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram138_run box17503_8_gram138_left_eq box17503_8_gram138_right_eq box17503_8_gram139_checked box17503_8_gram140_checked

def box17503_8_gram128 : Tree 11 := .split 1 0x84a1 8 10 (-172840822932960) box17503_8_gram129 box17503_8_gram138
private theorem box17503_8_gram128_checked : box17503_8_gram128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram106_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram128_run box17503_8_gram128_left_eq box17503_8_gram128_right_eq box17503_8_gram129_checked box17503_8_gram138_checked

def box17503_8_gram106 : Tree 11 := .split 0 0x0 1 10 (71858036567557) box17503_8_gram107 box17503_8_gram128
theorem box17503_8_gram106_checked : box17503_8_gram106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram105_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram106_run box17503_8_gram106_left_eq box17503_8_gram106_right_eq box17503_8_gram107_checked box17503_8_gram128_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
