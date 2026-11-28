module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_20_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram77_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75))).map Grid.toRows)
private def box30328_20_gram101_run0 : Option (Grid 12) := box30328_20_gram101_run0Rows.map Grid.ofRows
private theorem box30328_20_gram101_run0_eq : (box30328_20_gram77_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75)) = box30328_20_gram101_run0 := by decide +kernel

private theorem box30328_20_gram101_run : box30328_20_gram77_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75) = box30328_20_gram101_run0 :=
  box30328_20_gram101_run0_eq

private def box30328_20_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram101_run0 0 0 0 5 (93128684350646) false).map Grid.toRows)
private def box30328_20_gram101_left : Option (Grid 12) := box30328_20_gram101_leftRows.map Grid.ofRows
private theorem box30328_20_gram101_left_eq : splitChild? row30328Orientation.signs box30328_20_gram101_run0 0 0 0 5 (93128684350646) false = box30328_20_gram101_left := by decide +kernel

private def box30328_20_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram101_run0 0 0 0 5 (93128684350646) true).map Grid.toRows)
private def box30328_20_gram101_right : Option (Grid 12) := box30328_20_gram101_rightRows.map Grid.ofRows
private theorem box30328_20_gram101_right_eq : splitChild? row30328Orientation.signs box30328_20_gram101_run0 0 0 0 5 (93128684350646) true = box30328_20_gram101_right := by decide +kernel

private def box30328_20_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram101_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_20_gram102_run0 : Option (Grid 12) := box30328_20_gram102_run0Rows.map Grid.ofRows
private theorem box30328_20_gram102_run0_eq : (box30328_20_gram101_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_20_gram102_run0 := by decide +kernel

private theorem box30328_20_gram102_run : box30328_20_gram101_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_20_gram102_run0 :=
  box30328_20_gram102_run0_eq

private def box30328_20_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram102_run0 0 0 0 7 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram102_left : Option (Grid 12) := box30328_20_gram102_leftRows.map Grid.ofRows
private theorem box30328_20_gram102_left_eq : splitChild? row30328Orientation.signs box30328_20_gram102_run0 0 0 0 7 (138943994674910) false = box30328_20_gram102_left := by decide +kernel

private def box30328_20_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram102_run0 0 0 0 7 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram102_right : Option (Grid 12) := box30328_20_gram102_rightRows.map Grid.ofRows
private theorem box30328_20_gram102_right_eq : splitChild? row30328Orientation.signs box30328_20_gram102_run0 0 0 0 7 (138943994674910) true = box30328_20_gram102_right := by decide +kernel

private def box30328_20_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram102_left.bind (run row30328Orientation.signs 25 0xa1b753a771a532707120a1b771a5a07272a0a372a07272a03270a1b7a07272a0a07272a07120a07272a0a07272a071a5a072))).map Grid.toRows)
private def box30328_20_gram103_run0 : Option (Grid 12) := box30328_20_gram103_run0Rows.map Grid.ofRows
private theorem box30328_20_gram103_run0_eq : (box30328_20_gram102_left.bind (run row30328Orientation.signs 25 0xa1b753a771a532707120a1b771a5a07272a0a372a07272a03270a1b7a07272a0a07272a07120a07272a0a07272a071a5a072)) = box30328_20_gram103_run0 := by decide +kernel

private theorem box30328_20_gram103_run : box30328_20_gram102_left.bind (run row30328Orientation.signs 25 0xa1b753a771a532707120a1b771a5a07272a0a372a07272a03270a1b7a07272a0a07272a07120a07272a0a07272a071a5a072) = box30328_20_gram103_run0 :=
  box30328_20_gram103_run0_eq

private def box30328_20_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram103_run0 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram103_left : Option (Grid 12) := box30328_20_gram103_leftRows.map Grid.ofRows
private theorem box30328_20_gram103_left_eq : splitChild? row30328Orientation.signs box30328_20_gram103_run0 0 0 5 7 (-144259190227577) false = box30328_20_gram103_left := by decide +kernel

private def box30328_20_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram103_run0 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram103_right : Option (Grid 12) := box30328_20_gram103_rightRows.map Grid.ofRows
private theorem box30328_20_gram103_right_eq : splitChild? row30328Orientation.signs box30328_20_gram103_run0 0 0 5 7 (-144259190227577) true = box30328_20_gram103_right := by decide +kernel

private def box30328_20_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram103_left.bind (run row30328Orientation.signs 8 0x71a5a3723270532072a0a07272a0ba75))).map Grid.toRows)
private def box30328_20_gram104_run0 : Option (Grid 12) := box30328_20_gram104_run0Rows.map Grid.ofRows
private theorem box30328_20_gram104_run0_eq : (box30328_20_gram103_left.bind (run row30328Orientation.signs 8 0x71a5a3723270532072a0a07272a0ba75)) = box30328_20_gram104_run0 := by decide +kernel

private theorem box30328_20_gram104_run : box30328_20_gram103_left.bind (run row30328Orientation.signs 8 0x71a5a3723270532072a0a07272a0ba75) = box30328_20_gram104_run0 :=
  box30328_20_gram104_run0_eq

private def box30328_20_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram104_run0 0 0 0 5 (81674856769580) false).map Grid.toRows)
private def box30328_20_gram104_left : Option (Grid 12) := box30328_20_gram104_leftRows.map Grid.ofRows
private theorem box30328_20_gram104_left_eq : splitChild? row30328Orientation.signs box30328_20_gram104_run0 0 0 0 5 (81674856769580) false = box30328_20_gram104_left := by decide +kernel

private def box30328_20_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram104_run0 0 0 0 5 (81674856769580) true).map Grid.toRows)
private def box30328_20_gram104_right : Option (Grid 12) := box30328_20_gram104_rightRows.map Grid.ofRows
private theorem box30328_20_gram104_right_eq : splitChild? row30328Orientation.signs box30328_20_gram104_run0 0 0 0 5 (81674856769580) true = box30328_20_gram104_right := by decide +kernel

private def box30328_20_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram104_left.bind (run row30328Orientation.signs 30 0x705353705320321053b731b7b3a571a5a37272a03270532071203120a1b7a0b5b073a07272a032707120b3a5a372a07272a0a0b5b073b3a521505320))).map Grid.toRows)
private def box30328_20_gram105_run0 : Option (Grid 12) := box30328_20_gram105_run0Rows.map Grid.ofRows
private theorem box30328_20_gram105_run0_eq : (box30328_20_gram104_left.bind (run row30328Orientation.signs 30 0x705353705320321053b731b7b3a571a5a37272a03270532071203120a1b7a0b5b073a07272a032707120b3a5a372a07272a0a0b5b073b3a521505320)) = box30328_20_gram105_run0 := by decide +kernel

private theorem box30328_20_gram105_run : box30328_20_gram104_left.bind (run row30328Orientation.signs 30 0x705353705320321053b731b7b3a571a5a37272a03270532071203120a1b7a0b5b073a07272a032707120b3a5a372a07272a0a0b5b073b3a521505320) = box30328_20_gram105_run0 :=
  box30328_20_gram105_run0_eq

def box30328_20_gram105 : Tree 12 := .close 30 0x705353705320321053b731b7b3a571a5a37272a03270532071203120a1b7a0b5b073a07272a032707120b3a5a372a07272a0a0b5b073b3a521505320
private theorem box30328_20_gram105_checked : box30328_20_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram104_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram105_run (by decide +kernel)

private def box30328_20_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram104_right.bind (run row30328Orientation.signs 23 0x75305320321053b731b7b3a5b1a571a5a175531053b7a1b731b7b3a5a37232707120721071a5a1b7712031202150))).map Grid.toRows)
private def box30328_20_gram106_run0 : Option (Grid 12) := box30328_20_gram106_run0Rows.map Grid.ofRows
private theorem box30328_20_gram106_run0_eq : (box30328_20_gram104_right.bind (run row30328Orientation.signs 23 0x75305320321053b731b7b3a5b1a571a5a175531053b7a1b731b7b3a5a37232707120721071a5a1b7712031202150)) = box30328_20_gram106_run0 := by decide +kernel

private theorem box30328_20_gram106_run : box30328_20_gram104_right.bind (run row30328Orientation.signs 23 0x75305320321053b731b7b3a5b1a571a5a175531053b7a1b731b7b3a5a37232707120721071a5a1b7712031202150) = box30328_20_gram106_run0 :=
  box30328_20_gram106_run0_eq

def box30328_20_gram106 : Tree 12 := .close 23 0x75305320321053b731b7b3a5b1a571a5a175531053b7a1b731b7b3a5a37232707120721071a5a1b7712031202150
private theorem box30328_20_gram106_checked : box30328_20_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram104_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram106_run (by decide +kernel)

def box30328_20_gram104 : Tree 12 := .split 8 0x71a5a3723270532072a0a07272a0ba75 0 5 (81674856769580) box30328_20_gram105 box30328_20_gram106
private theorem box30328_20_gram104_checked : box30328_20_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram103_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram104_run box30328_20_gram104_left_eq box30328_20_gram104_right_eq box30328_20_gram105_checked box30328_20_gram106_checked

private def box30328_20_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram103_right.bind (run row30328Orientation.signs 15 0x30525032325153703250312053b731b7b3a7b3a571a5ba75a37272a05320))).map Grid.toRows)
private def box30328_20_gram107_run0 : Option (Grid 12) := box30328_20_gram107_run0Rows.map Grid.ofRows
private theorem box30328_20_gram107_run0_eq : (box30328_20_gram103_right.bind (run row30328Orientation.signs 15 0x30525032325153703250312053b731b7b3a7b3a571a5ba75a37272a05320)) = box30328_20_gram107_run0 := by decide +kernel

private theorem box30328_20_gram107_run : box30328_20_gram103_right.bind (run row30328Orientation.signs 15 0x30525032325153703250312053b731b7b3a7b3a571a5ba75a37272a05320) = box30328_20_gram107_run0 :=
  box30328_20_gram107_run0_eq

def box30328_20_gram107 : Tree 12 := .close 15 0x30525032325153703250312053b731b7b3a7b3a571a5ba75a37272a05320
private theorem box30328_20_gram107_checked : box30328_20_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram103_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram107_run (by decide +kernel)

def box30328_20_gram103 : Tree 12 := .split 25 0xa1b753a771a532707120a1b771a5a07272a0a372a07272a03270a1b7a07272a0a07272a07120a07272a0a07272a071a5a072 5 7 (-144259190227577) box30328_20_gram104 box30328_20_gram107
private theorem box30328_20_gram103_checked : box30328_20_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram102_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram103_run box30328_20_gram103_left_eq box30328_20_gram103_right_eq box30328_20_gram104_checked box30328_20_gram107_checked

private def box30328_20_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram102_right.bind (run row30328Orientation.signs 32 0x763063b8b3a560738653a372637260723270726076206520632053b7b3a56073532063b8b3a5a372327086506520532060738053607272a063b853b7b3a5a372a07272a0637032708650532080536572a072607272a03270532053a7a372a07272a03270a07272a0a07272a06372a07272a6a073a67232707230))).map Grid.toRows)
private def box30328_20_gram108_run0 : Option (Grid 12) := box30328_20_gram108_run0Rows.map Grid.ofRows
private theorem box30328_20_gram108_run0_eq : (box30328_20_gram102_right.bind (run row30328Orientation.signs 32 0x763063b8b3a560738653a372637260723270726076206520632053b7b3a56073532063b8b3a5a372327086506520532060738053607272a063b853b7b3a5a372a07272a0637032708650532080536572a072607272a03270532053a7a372a07272a03270a07272a0a07272a06372a07272a6a073a67232707230)) = box30328_20_gram108_run0 := by decide +kernel

private def box30328_20_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram108_run0.bind (run row30328Orientation.signs 29 0x763063b8b3a560738653a372637260723270726076206520632053b7b3a56073532063b8b3a5a372327086506520532060738053607272a063b8))).map Grid.toRows)
private def box30328_20_gram108_run32 : Option (Grid 12) := box30328_20_gram108_run32Rows.map Grid.ofRows
private theorem box30328_20_gram108_run32_eq : (box30328_20_gram108_run0.bind (run row30328Orientation.signs 29 0x763063b8b3a560738653a372637260723270726076206520632053b7b3a56073532063b8b3a5a372327086506520532060738053607272a063b8)) = box30328_20_gram108_run32 := by decide +kernel

private theorem box30328_20_gram108_run : box30328_20_gram102_right.bind (run row30328Orientation.signs 61 0x763063b8b3a560738653a372637260723270726076206520632053b7b3a56073532063b8b3a5a372327086506520532060738053607272a063b853b7b3a5a372a07272a0637032708650532080536572a072607272a03270532053a7a372a07272a03270a07272a0a07272a06372a07272a6a073a67232707230) = box30328_20_gram108_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x763063b8b3a560738653a372637260723270726076206520632053b7b3a56073532063b8b3a5a372327086506520532060738053607272a063b853b7b3a5a372a07272a0637032708650532080536572a072607272a03270532053a7a372a07272a03270a07272a0a07272a06372a07272a6a073a67232707230 box30328_20_gram108_run0_eq (box30328_20_gram108_run32_eq)

def box30328_20_gram108 : Tree 12 := .close 61 0x763063b8b3a560738653a372637260723270726076206520632053b7b3a56073532063b8b3a5a372327086506520532060738053607272a063b853b7b3a5a372a07272a0637032708650532080536572a072607272a03270532053a7a372a07272a03270a07272a0a07272a06372a07272a6a073a67232707230
private theorem box30328_20_gram108_checked : box30328_20_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram102_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram108_run (by decide +kernel)

def box30328_20_gram102 : Tree 12 := .split 1 0x2150 0 7 (138943994674910) box30328_20_gram103 box30328_20_gram108
private theorem box30328_20_gram102_checked : box30328_20_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram101_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram102_run box30328_20_gram102_left_eq box30328_20_gram102_right_eq box30328_20_gram103_checked box30328_20_gram108_checked

private def box30328_20_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram101_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_20_gram109_run0 : Option (Grid 12) := box30328_20_gram109_run0Rows.map Grid.ofRows
private theorem box30328_20_gram109_run0_eq : (box30328_20_gram101_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_20_gram109_run0 := by decide +kernel

private theorem box30328_20_gram109_run : box30328_20_gram101_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_20_gram109_run0 :=
  box30328_20_gram109_run0_eq

private def box30328_20_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram109_run0 0 0 0 7 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram109_left : Option (Grid 12) := box30328_20_gram109_leftRows.map Grid.ofRows
private theorem box30328_20_gram109_left_eq : splitChild? row30328Orientation.signs box30328_20_gram109_run0 0 0 0 7 (138943994674910) false = box30328_20_gram109_left := by decide +kernel

private def box30328_20_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram109_run0 0 0 0 7 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram109_right : Option (Grid 12) := box30328_20_gram109_rightRows.map Grid.ofRows
private theorem box30328_20_gram109_right_eq : splitChild? row30328Orientation.signs box30328_20_gram109_run0 0 0 0 7 (138943994674910) true = box30328_20_gram109_right := by decide +kernel

private def box30328_20_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram109_left.bind (run row30328Orientation.signs 13 0xa07272a0a1b7a07272a071a5a07272a0a1b7a07272a0a0727120))).map Grid.toRows)
private def box30328_20_gram110_run0 : Option (Grid 12) := box30328_20_gram110_run0Rows.map Grid.ofRows
private theorem box30328_20_gram110_run0_eq : (box30328_20_gram109_left.bind (run row30328Orientation.signs 13 0xa07272a0a1b7a07272a071a5a07272a0a1b7a07272a0a0727120)) = box30328_20_gram110_run0 := by decide +kernel

private theorem box30328_20_gram110_run : box30328_20_gram109_left.bind (run row30328Orientation.signs 13 0xa07272a0a1b7a07272a071a5a07272a0a1b7a07272a0a0727120) = box30328_20_gram110_run0 :=
  box30328_20_gram110_run0_eq

private def box30328_20_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram110_run0 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram110_left : Option (Grid 12) := box30328_20_gram110_leftRows.map Grid.ofRows
private theorem box30328_20_gram110_left_eq : splitChild? row30328Orientation.signs box30328_20_gram110_run0 0 0 5 7 (-144259190227577) false = box30328_20_gram110_left := by decide +kernel

private def box30328_20_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram110_run0 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram110_right : Option (Grid 12) := box30328_20_gram110_rightRows.map Grid.ofRows
private theorem box30328_20_gram110_right_eq : splitChild? row30328Orientation.signs box30328_20_gram110_run0 0 0 5 7 (-144259190227577) true = box30328_20_gram110_right := by decide +kernel

private def box30328_20_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram110_left.bind (run row30328Orientation.signs 7 0x71a572a03270a1b7ba75a07272a0))).map Grid.toRows)
private def box30328_20_gram111_run0 : Option (Grid 12) := box30328_20_gram111_run0Rows.map Grid.ofRows
private theorem box30328_20_gram111_run0_eq : (box30328_20_gram110_left.bind (run row30328Orientation.signs 7 0x71a572a03270a1b7ba75a07272a0)) = box30328_20_gram111_run0 := by decide +kernel

private theorem box30328_20_gram111_run : box30328_20_gram110_left.bind (run row30328Orientation.signs 7 0x71a572a03270a1b7ba75a07272a0) = box30328_20_gram111_run0 :=
  box30328_20_gram111_run0_eq

private def box30328_20_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram111_run0 0 0 0 5 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram111_left : Option (Grid 12) := box30328_20_gram111_leftRows.map Grid.ofRows
private theorem box30328_20_gram111_left_eq : splitChild? row30328Orientation.signs box30328_20_gram111_run0 0 0 0 5 (104582511931712) false = box30328_20_gram111_left := by decide +kernel

private def box30328_20_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram111_run0 0 0 0 5 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram111_right : Option (Grid 12) := box30328_20_gram111_rightRows.map Grid.ofRows
private theorem box30328_20_gram111_right_eq : splitChild? row30328Orientation.signs box30328_20_gram111_run0 0 0 0 5 (104582511931712) true = box30328_20_gram111_right := by decide +kernel

private def box30328_20_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram111_left.bind (run row30328Orientation.signs 32 0x60b880b7b0878675b075b0738753805370536072b35253705320321053b731b7b3a571a5a175a37253203210a1b753a7a3723172b27132707120721071a5a1b7712031202150))).map Grid.toRows)
private def box30328_20_gram112_run0 : Option (Grid 12) := box30328_20_gram112_run0Rows.map Grid.ofRows
private theorem box30328_20_gram112_run0_eq : (box30328_20_gram111_left.bind (run row30328Orientation.signs 32 0x60b880b7b0878675b075b0738753805370536072b35253705320321053b731b7b3a571a5a175a37253203210a1b753a7a3723172b27132707120721071a5a1b7712031202150)) = box30328_20_gram112_run0 := by decide +kernel

private def box30328_20_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram112_run0.bind (run row30328Orientation.signs 3 0x60b880b7b087))).map Grid.toRows)
private def box30328_20_gram112_run32 : Option (Grid 12) := box30328_20_gram112_run32Rows.map Grid.ofRows
private theorem box30328_20_gram112_run32_eq : (box30328_20_gram112_run0.bind (run row30328Orientation.signs 3 0x60b880b7b087)) = box30328_20_gram112_run32 := by decide +kernel

private theorem box30328_20_gram112_run : box30328_20_gram111_left.bind (run row30328Orientation.signs 35 0x60b880b7b0878675b075b0738753805370536072b35253705320321053b731b7b3a571a5a175a37253203210a1b753a7a3723172b27132707120721071a5a1b7712031202150) = box30328_20_gram112_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x60b880b7b0878675b075b0738753805370536072b35253705320321053b731b7b3a571a5a175a37253203210a1b753a7a3723172b27132707120721071a5a1b7712031202150 box30328_20_gram112_run0_eq (box30328_20_gram112_run32_eq)

def box30328_20_gram112 : Tree 12 := .close 35 0x60b880b7b0878675b075b0738753805370536072b35253705320321053b731b7b3a571a5a175a37253203210a1b753a7a3723172b27132707120721071a5a1b7712031202150
private theorem box30328_20_gram112_checked : box30328_20_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram111_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram112_run (by decide +kernel)

private def box30328_20_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram111_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_20_gram113_run0 : Option (Grid 12) := box30328_20_gram113_run0Rows.map Grid.ofRows
private theorem box30328_20_gram113_run0_eq : (box30328_20_gram111_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_20_gram113_run0 := by decide +kernel

private theorem box30328_20_gram113_run : box30328_20_gram111_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_20_gram113_run0 :=
  box30328_20_gram113_run0_eq

private def box30328_20_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram113_run0 0 0 0 7 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram113_left : Option (Grid 12) := box30328_20_gram113_leftRows.map Grid.ofRows
private theorem box30328_20_gram113_left_eq : splitChild? row30328Orientation.signs box30328_20_gram113_run0 0 0 0 7 (127490167093844) false = box30328_20_gram113_left := by decide +kernel

private def box30328_20_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram113_run0 0 0 0 7 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram113_right : Option (Grid 12) := box30328_20_gram113_rightRows.map Grid.ofRows
private theorem box30328_20_gram113_right_eq : splitChild? row30328Orientation.signs box30328_20_gram113_run0 0 0 0 7 (127490167093844) true = box30328_20_gram113_right := by decide +kernel

private def box30328_20_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram113_left.bind (run row30328Orientation.signs 23 0x658386536572637276b15370725053207210321031b7b3a753a7b1a571a5a175a372617272513270715071207210))).map Grid.toRows)
private def box30328_20_gram114_run0 : Option (Grid 12) := box30328_20_gram114_run0Rows.map Grid.ofRows
private theorem box30328_20_gram114_run0_eq : (box30328_20_gram113_left.bind (run row30328Orientation.signs 23 0x658386536572637276b15370725053207210321031b7b3a753a7b1a571a5a175a372617272513270715071207210)) = box30328_20_gram114_run0 := by decide +kernel

private theorem box30328_20_gram114_run : box30328_20_gram113_left.bind (run row30328Orientation.signs 23 0x658386536572637276b15370725053207210321031b7b3a753a7b1a571a5a175a372617272513270715071207210) = box30328_20_gram114_run0 :=
  box30328_20_gram114_run0_eq

def box30328_20_gram114 : Tree 12 := .close 23 0x658386536572637276b15370725053207210321031b7b3a753a7b1a571a5a175a372617272513270715071207210
private theorem box30328_20_gram114_checked : box30328_20_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram113_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram114_run (by decide +kernel)

private def box30328_20_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram113_right.bind (run row30328Orientation.signs 32 0x6532321063b853b7658386536372b352865031505320b210321063b853b731b7b3a5b1a571a5a175b0736572a372607272a086505320712053a7a0738073b3a26572a372a072607232707230))).map Grid.toRows)
private def box30328_20_gram115_run0 : Option (Grid 12) := box30328_20_gram115_run0Rows.map Grid.ofRows
private theorem box30328_20_gram115_run0_eq : (box30328_20_gram113_right.bind (run row30328Orientation.signs 32 0x6532321063b853b7658386536372b352865031505320b210321063b853b731b7b3a5b1a571a5a175b0736572a372607272a086505320712053a7a0738073b3a26572a372a072607232707230)) = box30328_20_gram115_run0 := by decide +kernel

private def box30328_20_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram115_run0.bind (run row30328Orientation.signs 6 0x6532321063b853b765838653))).map Grid.toRows)
private def box30328_20_gram115_run32 : Option (Grid 12) := box30328_20_gram115_run32Rows.map Grid.ofRows
private theorem box30328_20_gram115_run32_eq : (box30328_20_gram115_run0.bind (run row30328Orientation.signs 6 0x6532321063b853b765838653)) = box30328_20_gram115_run32 := by decide +kernel

private theorem box30328_20_gram115_run : box30328_20_gram113_right.bind (run row30328Orientation.signs 38 0x6532321063b853b7658386536372b352865031505320b210321063b853b731b7b3a5b1a571a5a175b0736572a372607272a086505320712053a7a0738073b3a26572a372a072607232707230) = box30328_20_gram115_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x6532321063b853b7658386536372b352865031505320b210321063b853b731b7b3a5b1a571a5a175b0736572a372607272a086505320712053a7a0738073b3a26572a372a072607232707230 box30328_20_gram115_run0_eq (box30328_20_gram115_run32_eq)

def box30328_20_gram115 : Tree 12 := .close 38 0x6532321063b853b7658386536372b352865031505320b210321063b853b731b7b3a5b1a571a5a175b0736572a372607272a086505320712053a7a0738073b3a26572a372a072607232707230
private theorem box30328_20_gram115_checked : box30328_20_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram113_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram115_run (by decide +kernel)

def box30328_20_gram113 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (127490167093844) box30328_20_gram114 box30328_20_gram115
private theorem box30328_20_gram113_checked : box30328_20_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram111_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram113_run box30328_20_gram113_left_eq box30328_20_gram113_right_eq box30328_20_gram114_checked box30328_20_gram115_checked

def box30328_20_gram111 : Tree 12 := .split 7 0x71a572a03270a1b7ba75a07272a0 0 5 (104582511931712) box30328_20_gram112 box30328_20_gram113
private theorem box30328_20_gram111_checked : box30328_20_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram110_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram111_run box30328_20_gram111_left_eq box30328_20_gram111_right_eq box30328_20_gram112_checked box30328_20_gram113_checked

private def box30328_20_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram110_right.bind (run row30328Orientation.signs 32 0xa320a3b7a0b5b3a5b075b073b3525320b210321053b731b7b3a5b1a5a175a372b05232705320b210721053a7b0a771a5a372a0513270a1b7b3a771a5ba7572a0))).map Grid.toRows)
private def box30328_20_gram116_run0 : Option (Grid 12) := box30328_20_gram116_run0Rows.map Grid.ofRows
private theorem box30328_20_gram116_run0_eq : (box30328_20_gram110_right.bind (run row30328Orientation.signs 32 0xa320a3b7a0b5b3a5b075b073b3525320b210321053b731b7b3a5b1a5a175a372b05232705320b210721053a7b0a771a5a372a0513270a1b7b3a771a5ba7572a0)) = box30328_20_gram116_run0 := by decide +kernel

private theorem box30328_20_gram116_run : box30328_20_gram110_right.bind (run row30328Orientation.signs 32 0xa320a3b7a0b5b3a5b075b073b3525320b210321053b731b7b3a5b1a5a175a372b05232705320b210721053a7b0a771a5a372a0513270a1b7b3a771a5ba7572a0) = box30328_20_gram116_run0 :=
  box30328_20_gram116_run0_eq

def box30328_20_gram116 : Tree 12 := .close 32 0xa320a3b7a0b5b3a5b075b073b3525320b210321053b731b7b3a5b1a5a175a372b05232705320b210721053a7b0a771a5a372a0513270a1b7b3a771a5ba7572a0
private theorem box30328_20_gram116_checked : box30328_20_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram110_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram116_run (by decide +kernel)

def box30328_20_gram110 : Tree 12 := .split 13 0xa07272a0a1b7a07272a071a5a07272a0a1b7a07272a0a0727120 5 7 (-144259190227577) box30328_20_gram111 box30328_20_gram116
private theorem box30328_20_gram110_checked : box30328_20_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram109_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram110_run box30328_20_gram110_left_eq box30328_20_gram110_right_eq box30328_20_gram111_checked box30328_20_gram116_checked

private def box30328_20_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram109_right.bind (run row30328Orientation.signs 22 0x53a771206572a372a072607272a0a07272a0a07272a03270a07272a06372a07272a6a0738073a67232707230))).map Grid.toRows)
private def box30328_20_gram117_run0 : Option (Grid 12) := box30328_20_gram117_run0Rows.map Grid.ofRows
private theorem box30328_20_gram117_run0_eq : (box30328_20_gram109_right.bind (run row30328Orientation.signs 22 0x53a771206572a372a072607272a0a07272a0a07272a03270a07272a06372a07272a6a0738073a67232707230)) = box30328_20_gram117_run0 := by decide +kernel

private theorem box30328_20_gram117_run : box30328_20_gram109_right.bind (run row30328Orientation.signs 22 0x53a771206572a372a072607272a0a07272a0a07272a03270a07272a06372a07272a6a0738073a67232707230) = box30328_20_gram117_run0 :=
  box30328_20_gram117_run0_eq

private def box30328_20_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram117_run0 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram117_left : Option (Grid 12) := box30328_20_gram117_leftRows.map Grid.ofRows
private theorem box30328_20_gram117_left_eq : splitChild? row30328Orientation.signs box30328_20_gram117_run0 0 0 5 7 (-144259190227577) false = box30328_20_gram117_left := by decide +kernel

private def box30328_20_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram117_run0 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram117_right : Option (Grid 12) := box30328_20_gram117_rightRows.map Grid.ofRows
private theorem box30328_20_gram117_right_eq : splitChild? row30328Orientation.signs box30328_20_gram117_run0 0 0 5 7 (-144259190227577) true = box30328_20_gram117_right := by decide +kernel

private def box30328_20_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram117_left.bind (run row30328Orientation.signs 32 0x321032878276317671a57685638586758765658353826372a172617287323270726071608250873076206520612063b853b782b66073805386526052b3a08250b21063b853b782b6b07380538652b0528052b3a082508230b21053b782b6b07380536572a372a072b052b3a072a086505320b21053b7b073b3a2a372a072b052605272a063703270b2a7b2a5ba756572a07272a0))).map Grid.toRows)
private def box30328_20_gram118_run0 : Option (Grid 12) := box30328_20_gram118_run0Rows.map Grid.ofRows
private theorem box30328_20_gram118_run0_eq : (box30328_20_gram117_left.bind (run row30328Orientation.signs 32 0x321032878276317671a57685638586758765658353826372a172617287323270726071608250873076206520612063b853b782b66073805386526052b3a08250b21063b853b782b6b07380538652b0528052b3a082508230b21053b782b6b07380536572a372a072b052b3a072a086505320b21053b7b073b3a2a372a072b052605272a063703270b2a7b2a5ba756572a07272a0)) = box30328_20_gram118_run0 := by decide +kernel

private def box30328_20_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram118_run0.bind (run row30328Orientation.signs 32 0x321032878276317671a57685638586758765658353826372a172617287323270726071608250873076206520612063b853b782b66073805386526052b3a08250b21063b853b782b6b07380538652b0528052b3a0))).map Grid.toRows)
private def box30328_20_gram118_run32 : Option (Grid 12) := box30328_20_gram118_run32Rows.map Grid.ofRows
private theorem box30328_20_gram118_run32_eq : (box30328_20_gram118_run0.bind (run row30328Orientation.signs 32 0x321032878276317671a57685638586758765658353826372a172617287323270726071608250873076206520612063b853b782b66073805386526052b3a08250b21063b853b782b6b07380538652b0528052b3a0)) = box30328_20_gram118_run32 := by decide +kernel

private def box30328_20_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram118_run32.bind (run row30328Orientation.signs 10 0x321032878276317671a576856385867587656583))).map Grid.toRows)
private def box30328_20_gram118_run64 : Option (Grid 12) := box30328_20_gram118_run64Rows.map Grid.ofRows
private theorem box30328_20_gram118_run64_eq : (box30328_20_gram118_run32.bind (run row30328Orientation.signs 10 0x321032878276317671a576856385867587656583)) = box30328_20_gram118_run64 := by decide +kernel

private theorem box30328_20_gram118_run : box30328_20_gram117_left.bind (run row30328Orientation.signs 74 0x321032878276317671a57685638586758765658353826372a172617287323270726071608250873076206520612063b853b782b66073805386526052b3a08250b21063b853b782b6b07380538652b0528052b3a082508230b21053b782b6b07380536572a372a072b052b3a072a086505320b21053b7b073b3a2a372a072b052605272a063703270b2a7b2a5ba756572a07272a0) = box30328_20_gram118_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x321032878276317671a57685638586758765658353826372a172617287323270726071608250873076206520612063b853b782b66073805386526052b3a08250b21063b853b782b6b07380538652b0528052b3a082508230b21053b782b6b07380536572a372a072b052b3a072a086505320b21053b7b073b3a2a372a072b052605272a063703270b2a7b2a5ba756572a07272a0 box30328_20_gram118_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x321032878276317671a57685638586758765658353826372a172617287323270726071608250873076206520612063b853b782b66073805386526052b3a08250b21063b853b782b6b07380538652b0528052b3a0 box30328_20_gram118_run32_eq (box30328_20_gram118_run64_eq))

def box30328_20_gram118 : Tree 12 := .close 74 0x321032878276317671a57685638586758765658353826372a172617287323270726071608250873076206520612063b853b782b66073805386526052b3a08250b21063b853b782b6b07380538652b0528052b3a082508230b21053b782b6b07380536572a372a072b052b3a072a086505320b21053b7b073b3a2a372a072b052605272a063703270b2a7b2a5ba756572a07272a0
private theorem box30328_20_gram118_checked : box30328_20_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram117_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram118_run (by decide +kernel)

private def box30328_20_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram117_right.bind (run row30328Orientation.signs 28 0x763272a0a230321063b8a3b731b7b3a5b1a571a58653637286503250532063b8a3b753b7a1b765a7b3a7b3a5ba75a37272a0327086505320))).map Grid.toRows)
private def box30328_20_gram119_run0 : Option (Grid 12) := box30328_20_gram119_run0Rows.map Grid.ofRows
private theorem box30328_20_gram119_run0_eq : (box30328_20_gram117_right.bind (run row30328Orientation.signs 28 0x763272a0a230321063b8a3b731b7b3a5b1a571a58653637286503250532063b8a3b753b7a1b765a7b3a7b3a5ba75a37272a0327086505320)) = box30328_20_gram119_run0 := by decide +kernel

private theorem box30328_20_gram119_run : box30328_20_gram117_right.bind (run row30328Orientation.signs 28 0x763272a0a230321063b8a3b731b7b3a5b1a571a58653637286503250532063b8a3b753b7a1b765a7b3a7b3a5ba75a37272a0327086505320) = box30328_20_gram119_run0 :=
  box30328_20_gram119_run0_eq

def box30328_20_gram119 : Tree 12 := .close 28 0x763272a0a230321063b8a3b731b7b3a5b1a571a58653637286503250532063b8a3b753b7a1b765a7b3a7b3a5ba75a37272a0327086505320
private theorem box30328_20_gram119_checked : box30328_20_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram117_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram119_run (by decide +kernel)

def box30328_20_gram117 : Tree 12 := .split 22 0x53a771206572a372a072607272a0a07272a0a07272a03270a07272a06372a07272a6a0738073a67232707230 5 7 (-144259190227577) box30328_20_gram118 box30328_20_gram119
private theorem box30328_20_gram117_checked : box30328_20_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram109_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram117_run box30328_20_gram117_left_eq box30328_20_gram117_right_eq box30328_20_gram118_checked box30328_20_gram119_checked

def box30328_20_gram109 : Tree 12 := .split 2 0x31202150 0 7 (138943994674910) box30328_20_gram110 box30328_20_gram117
private theorem box30328_20_gram109_checked : box30328_20_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram101_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram109_run box30328_20_gram109_left_eq box30328_20_gram109_right_eq box30328_20_gram110_checked box30328_20_gram117_checked

def box30328_20_gram101 : Tree 12 := .split 3 0x65a7a1b5ba75 0 5 (93128684350646) box30328_20_gram102 box30328_20_gram109
theorem box30328_20_gram101_checked : box30328_20_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram77_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram101_run box30328_20_gram101_left_eq box30328_20_gram101_right_eq box30328_20_gram102_checked box30328_20_gram109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
