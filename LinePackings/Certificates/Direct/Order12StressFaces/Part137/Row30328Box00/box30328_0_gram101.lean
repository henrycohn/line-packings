module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

/-! # Gram checks for row 30328 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_0_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram87_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_0_gram101_run0 : Option (Grid 12) := box30328_0_gram101_run0Rows.map Grid.ofRows
private theorem box30328_0_gram101_run0_eq : (box30328_0_gram87_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_0_gram101_run0 := by decide +kernel

private theorem box30328_0_gram101_run : box30328_0_gram87_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_0_gram101_run0 :=
  box30328_0_gram101_run0_eq

private def box30328_0_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram101_run0 0 0 0 7 (84995899205686) false).map Grid.toRows)
private def box30328_0_gram101_left : Option (Grid 12) := box30328_0_gram101_leftRows.map Grid.ofRows
private theorem box30328_0_gram101_left_eq : splitChild? row30328Orientation.signs box30328_0_gram101_run0 0 0 0 7 (84995899205686) false = box30328_0_gram101_left := by decide +kernel

private def box30328_0_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram101_run0 0 0 0 7 (84995899205686) true).map Grid.toRows)
private def box30328_0_gram101_right : Option (Grid 12) := box30328_0_gram101_rightRows.map Grid.ofRows
private theorem box30328_0_gram101_right_eq : splitChild? row30328Orientation.signs box30328_0_gram101_run0 0 0 0 7 (84995899205686) true = box30328_0_gram101_right := by decide +kernel

private theorem box30328_0_gram102_run : box30328_0_gram101_left.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram101_left :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram101_left

private def box30328_0_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram101_left 0 0 0 5 (132586579960203) false).map Grid.toRows)
private def box30328_0_gram102_left : Option (Grid 12) := box30328_0_gram102_leftRows.map Grid.ofRows
private theorem box30328_0_gram102_left_eq : splitChild? row30328Orientation.signs box30328_0_gram101_left 0 0 0 5 (132586579960203) false = box30328_0_gram102_left := by decide +kernel

private def box30328_0_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram101_left 0 0 0 5 (132586579960203) true).map Grid.toRows)
private def box30328_0_gram102_right : Option (Grid 12) := box30328_0_gram102_rightRows.map Grid.ofRows
private theorem box30328_0_gram102_right_eq : splitChild? row30328Orientation.signs box30328_0_gram101_left 0 0 0 5 (132586579960203) true = box30328_0_gram102_right := by decide +kernel

private def box30328_0_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram102_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_0_gram103_run0 : Option (Grid 12) := box30328_0_gram103_run0Rows.map Grid.ofRows
private theorem box30328_0_gram103_run0_eq : (box30328_0_gram102_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_0_gram103_run0 := by decide +kernel

private theorem box30328_0_gram103_run : box30328_0_gram102_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_0_gram103_run0 :=
  box30328_0_gram103_run0_eq

private def box30328_0_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram103_run0 0 0 5 7 (-134414407414795) false).map Grid.toRows)
private def box30328_0_gram103_left : Option (Grid 12) := box30328_0_gram103_leftRows.map Grid.ofRows
private theorem box30328_0_gram103_left_eq : splitChild? row30328Orientation.signs box30328_0_gram103_run0 0 0 5 7 (-134414407414795) false = box30328_0_gram103_left := by decide +kernel

private def box30328_0_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram103_run0 0 0 5 7 (-134414407414795) true).map Grid.toRows)
private def box30328_0_gram103_right : Option (Grid 12) := box30328_0_gram103_rightRows.map Grid.ofRows
private theorem box30328_0_gram103_right_eq : splitChild? row30328Orientation.signs box30328_0_gram103_run0 0 0 5 7 (-134414407414795) true = box30328_0_gram103_right := by decide +kernel

private def box30328_0_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram103_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_0_gram104_run0 : Option (Grid 12) := box30328_0_gram104_run0Rows.map Grid.ofRows
private theorem box30328_0_gram104_run0_eq : (box30328_0_gram103_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_0_gram104_run0 := by decide +kernel

private theorem box30328_0_gram104_run : box30328_0_gram103_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_0_gram104_run0 :=
  box30328_0_gram104_run0_eq

def box30328_0_gram104 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_0_gram104_checked : box30328_0_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram103_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram104_run (by decide +kernel)

private def box30328_0_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram103_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_0_gram105_run0 : Option (Grid 12) := box30328_0_gram105_run0Rows.map Grid.ofRows
private theorem box30328_0_gram105_run0_eq : (box30328_0_gram103_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75)) = box30328_0_gram105_run0 := by decide +kernel

private theorem box30328_0_gram105_run : box30328_0_gram103_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75) = box30328_0_gram105_run0 :=
  box30328_0_gram105_run0_eq

def box30328_0_gram105 : Tree 12 := .close 7 0x50717150712072b5b2a571a5ba75
private theorem box30328_0_gram105_checked : box30328_0_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram103_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram105_run (by decide +kernel)

def box30328_0_gram103 : Tree 12 := .split 1 0x2150 5 7 (-134414407414795) box30328_0_gram104 box30328_0_gram105
private theorem box30328_0_gram103_checked : box30328_0_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram102_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram103_run box30328_0_gram103_left_eq box30328_0_gram103_right_eq box30328_0_gram104_checked box30328_0_gram105_checked

private def box30328_0_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram102_right.bind (run row30328Orientation.signs 8 0xa051712072b5a152b052a052b2512150))).map Grid.toRows)
private def box30328_0_gram106_run0 : Option (Grid 12) := box30328_0_gram106_run0Rows.map Grid.ofRows
private theorem box30328_0_gram106_run0_eq : (box30328_0_gram102_right.bind (run row30328Orientation.signs 8 0xa051712072b5a152b052a052b2512150)) = box30328_0_gram106_run0 := by decide +kernel

private theorem box30328_0_gram106_run : box30328_0_gram102_right.bind (run row30328Orientation.signs 8 0xa051712072b5a152b052a052b2512150) = box30328_0_gram106_run0 :=
  box30328_0_gram106_run0_eq

private def box30328_0_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram106_run0 0 0 5 7 (-134414407414795) false).map Grid.toRows)
private def box30328_0_gram106_left : Option (Grid 12) := box30328_0_gram106_leftRows.map Grid.ofRows
private theorem box30328_0_gram106_left_eq : splitChild? row30328Orientation.signs box30328_0_gram106_run0 0 0 5 7 (-134414407414795) false = box30328_0_gram106_left := by decide +kernel

private def box30328_0_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram106_run0 0 0 5 7 (-134414407414795) true).map Grid.toRows)
private def box30328_0_gram106_right : Option (Grid 12) := box30328_0_gram106_rightRows.map Grid.ofRows
private theorem box30328_0_gram106_right_eq : splitChild? row30328Orientation.signs box30328_0_gram106_run0 0 0 5 7 (-134414407414795) true = box30328_0_gram106_right := by decide +kernel

private def box30328_0_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram106_left.bind (run row30328Orientation.signs 16 0x705171b07150b0a771a5a172b052a0517120721072b5a1b5b2a571a5ba7572a0))).map Grid.toRows)
private def box30328_0_gram107_run0 : Option (Grid 12) := box30328_0_gram107_run0Rows.map Grid.ofRows
private theorem box30328_0_gram107_run0_eq : (box30328_0_gram106_left.bind (run row30328Orientation.signs 16 0x705171b07150b0a771a5a172b052a0517120721072b5a1b5b2a571a5ba7572a0)) = box30328_0_gram107_run0 := by decide +kernel

private theorem box30328_0_gram107_run : box30328_0_gram106_left.bind (run row30328Orientation.signs 16 0x705171b07150b0a771a5a172b052a0517120721072b5a1b5b2a571a5ba7572a0) = box30328_0_gram107_run0 :=
  box30328_0_gram107_run0_eq

def box30328_0_gram107 : Tree 12 := .close 16 0x705171b07150b0a771a5a172b052a0517120721072b5a1b5b2a571a5ba7572a0
private theorem box30328_0_gram107_checked : box30328_0_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram106_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram107_run (by decide +kernel)

private def box30328_0_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram106_right.bind (run row30328Orientation.signs 8 0xb0a7b052a051a120b210a0b7b0a7ba75))).map Grid.toRows)
private def box30328_0_gram108_run0 : Option (Grid 12) := box30328_0_gram108_run0Rows.map Grid.ofRows
private theorem box30328_0_gram108_run0_eq : (box30328_0_gram106_right.bind (run row30328Orientation.signs 8 0xb0a7b052a051a120b210a0b7b0a7ba75)) = box30328_0_gram108_run0 := by decide +kernel

private theorem box30328_0_gram108_run : box30328_0_gram106_right.bind (run row30328Orientation.signs 8 0xb0a7b052a051a120b210a0b7b0a7ba75) = box30328_0_gram108_run0 :=
  box30328_0_gram108_run0_eq

def box30328_0_gram108 : Tree 12 := .close 8 0xb0a7b052a051a120b210a0b7b0a7ba75
private theorem box30328_0_gram108_checked : box30328_0_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram106_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram108_run (by decide +kernel)

def box30328_0_gram106 : Tree 12 := .split 8 0xa051712072b5a152b052a052b2512150 5 7 (-134414407414795) box30328_0_gram107 box30328_0_gram108
private theorem box30328_0_gram106_checked : box30328_0_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram102_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram106_run box30328_0_gram106_left_eq box30328_0_gram106_right_eq box30328_0_gram107_checked box30328_0_gram108_checked

def box30328_0_gram102 : Tree 12 := .split 0 0x0 0 5 (132586579960203) box30328_0_gram103 box30328_0_gram106
private theorem box30328_0_gram102_checked : box30328_0_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram101_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram102_run box30328_0_gram102_left_eq box30328_0_gram102_right_eq box30328_0_gram103_checked box30328_0_gram106_checked

private def box30328_0_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram101_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_0_gram109_run0 : Option (Grid 12) := box30328_0_gram109_run0Rows.map Grid.ofRows
private theorem box30328_0_gram109_run0_eq : (box30328_0_gram101_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_0_gram109_run0 := by decide +kernel

private theorem box30328_0_gram109_run : box30328_0_gram101_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_0_gram109_run0 :=
  box30328_0_gram109_run0_eq

private def box30328_0_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram109_run0 0 0 0 5 (132586579960203) false).map Grid.toRows)
private def box30328_0_gram109_left : Option (Grid 12) := box30328_0_gram109_leftRows.map Grid.ofRows
private theorem box30328_0_gram109_left_eq : splitChild? row30328Orientation.signs box30328_0_gram109_run0 0 0 0 5 (132586579960203) false = box30328_0_gram109_left := by decide +kernel

private def box30328_0_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram109_run0 0 0 0 5 (132586579960203) true).map Grid.toRows)
private def box30328_0_gram109_right : Option (Grid 12) := box30328_0_gram109_rightRows.map Grid.ofRows
private theorem box30328_0_gram109_right_eq : splitChild? row30328Orientation.signs box30328_0_gram109_run0 0 0 0 5 (132586579960203) true = box30328_0_gram109_right := by decide +kernel

private def box30328_0_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram109_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_0_gram110_run0 : Option (Grid 12) := box30328_0_gram110_run0Rows.map Grid.ofRows
private theorem box30328_0_gram110_run0_eq : (box30328_0_gram109_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_0_gram110_run0 := by decide +kernel

private theorem box30328_0_gram110_run : box30328_0_gram109_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_0_gram110_run0 :=
  box30328_0_gram110_run0_eq

private def box30328_0_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram110_run0 0 0 5 7 (-134414407414795) false).map Grid.toRows)
private def box30328_0_gram110_left : Option (Grid 12) := box30328_0_gram110_leftRows.map Grid.ofRows
private theorem box30328_0_gram110_left_eq : splitChild? row30328Orientation.signs box30328_0_gram110_run0 0 0 5 7 (-134414407414795) false = box30328_0_gram110_left := by decide +kernel

private def box30328_0_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram110_run0 0 0 5 7 (-134414407414795) true).map Grid.toRows)
private def box30328_0_gram110_right : Option (Grid 12) := box30328_0_gram110_rightRows.map Grid.ofRows
private theorem box30328_0_gram110_right_eq : splitChild? row30328Orientation.signs box30328_0_gram110_run0 0 0 5 7 (-134414407414795) true = box30328_0_gram110_right := by decide +kernel

private def box30328_0_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram110_left.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_0_gram111_run0 : Option (Grid 12) := box30328_0_gram111_run0Rows.map Grid.ofRows
private theorem box30328_0_gram111_run0_eq : (box30328_0_gram110_left.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_0_gram111_run0 := by decide +kernel

private theorem box30328_0_gram111_run : box30328_0_gram110_left.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_0_gram111_run0 :=
  box30328_0_gram111_run0_eq

def box30328_0_gram111 : Tree 12 := .close 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_0_gram111_checked : box30328_0_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram110_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram111_run (by decide +kernel)

private def box30328_0_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram110_right.bind (run row30328Orientation.signs 8 0xb0a7a0b5b075b052b210b0a7a0b5ba75))).map Grid.toRows)
private def box30328_0_gram112_run0 : Option (Grid 12) := box30328_0_gram112_run0Rows.map Grid.ofRows
private theorem box30328_0_gram112_run0_eq : (box30328_0_gram110_right.bind (run row30328Orientation.signs 8 0xb0a7a0b5b075b052b210b0a7a0b5ba75)) = box30328_0_gram112_run0 := by decide +kernel

private theorem box30328_0_gram112_run : box30328_0_gram110_right.bind (run row30328Orientation.signs 8 0xb0a7a0b5b075b052b210b0a7a0b5ba75) = box30328_0_gram112_run0 :=
  box30328_0_gram112_run0_eq

def box30328_0_gram112 : Tree 12 := .close 8 0xb0a7a0b5b075b052b210b0a7a0b5ba75
private theorem box30328_0_gram112_checked : box30328_0_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram110_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram112_run (by decide +kernel)

def box30328_0_gram110 : Tree 12 := .split 1 0x2150 5 7 (-134414407414795) box30328_0_gram111 box30328_0_gram112
private theorem box30328_0_gram110_checked : box30328_0_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram109_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram110_run box30328_0_gram110_left_eq box30328_0_gram110_right_eq box30328_0_gram111_checked box30328_0_gram112_checked

private def box30328_0_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram109_right.bind (run row30328Orientation.signs 3 0xb052b2512150))).map Grid.toRows)
private def box30328_0_gram113_run0 : Option (Grid 12) := box30328_0_gram113_run0Rows.map Grid.ofRows
private theorem box30328_0_gram113_run0_eq : (box30328_0_gram109_right.bind (run row30328Orientation.signs 3 0xb052b2512150)) = box30328_0_gram113_run0 := by decide +kernel

private theorem box30328_0_gram113_run : box30328_0_gram109_right.bind (run row30328Orientation.signs 3 0xb052b2512150) = box30328_0_gram113_run0 :=
  box30328_0_gram113_run0_eq

private def box30328_0_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram113_run0 0 0 5 7 (-134414407414795) false).map Grid.toRows)
private def box30328_0_gram113_left : Option (Grid 12) := box30328_0_gram113_leftRows.map Grid.ofRows
private theorem box30328_0_gram113_left_eq : splitChild? row30328Orientation.signs box30328_0_gram113_run0 0 0 5 7 (-134414407414795) false = box30328_0_gram113_left := by decide +kernel

private def box30328_0_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram113_run0 0 0 5 7 (-134414407414795) true).map Grid.toRows)
private def box30328_0_gram113_right : Option (Grid 12) := box30328_0_gram113_rightRows.map Grid.ofRows
private theorem box30328_0_gram113_right_eq : splitChild? row30328Orientation.signs box30328_0_gram113_run0 0 0 5 7 (-134414407414795) true = box30328_0_gram113_right := by decide +kernel

private def box30328_0_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram113_left.bind (run row30328Orientation.signs 32 0x876087308630763063b860b880b68675876587b380a3a8738073a8536572a372637253726072b052b271b071a051a1b071b072a032a0ba70b370a2702170b310531031b7a0b7b0a772b5b1a571a5a175b3a2a372b052b271a051a1b071b072a032707210a0b7b0a772b571a5a172b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_0_gram114_run0 : Option (Grid 12) := box30328_0_gram114_run0Rows.map Grid.ofRows
private theorem box30328_0_gram114_run0_eq : (box30328_0_gram113_left.bind (run row30328Orientation.signs 32 0x876087308630763063b860b880b68675876587b380a3a8738073a8536572a372637253726072b052b271b071a051a1b071b072a032a0ba70b370a2702170b310531031b7a0b7b0a772b5b1a571a5a175b3a2a372b052b271a051a1b071b072a032707210a0b7b0a772b571a5a172b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75)) = box30328_0_gram114_run0 := by decide +kernel

private def box30328_0_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram114_run0.bind (run row30328Orientation.signs 32 0x876087308630763063b860b880b68675876587b380a3a8738073a8536572a372637253726072b052b271b071a051a1b071b072a032a0ba70b370a2702170b310531031b7a0b7b0a772b5b1a5))).map Grid.toRows)
private def box30328_0_gram114_run32 : Option (Grid 12) := box30328_0_gram114_run32Rows.map Grid.ofRows
private theorem box30328_0_gram114_run32_eq : (box30328_0_gram114_run0.bind (run row30328Orientation.signs 32 0x876087308630763063b860b880b68675876587b380a3a8738073a8536572a372637253726072b052b271b071a051a1b071b072a032a0ba70b370a2702170b310531031b7a0b7b0a772b5b1a5)) = box30328_0_gram114_run32 := by decide +kernel

private def box30328_0_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram114_run32.bind (run row30328Orientation.signs 6 0x876087308630763063b860b8))).map Grid.toRows)
private def box30328_0_gram114_run64 : Option (Grid 12) := box30328_0_gram114_run64Rows.map Grid.ofRows
private theorem box30328_0_gram114_run64_eq : (box30328_0_gram114_run32.bind (run row30328Orientation.signs 6 0x876087308630763063b860b8)) = box30328_0_gram114_run64 := by decide +kernel

private theorem box30328_0_gram114_run : box30328_0_gram113_left.bind (run row30328Orientation.signs 70 0x876087308630763063b860b880b68675876587b380a3a8738073a8536572a372637253726072b052b271b071a051a1b071b072a032a0ba70b370a2702170b310531031b7a0b7b0a772b5b1a571a5a175b3a2a372b052b271a051a1b071b072a032707210a0b7b0a772b571a5a172b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75) = box30328_0_gram114_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x876087308630763063b860b880b68675876587b380a3a8738073a8536572a372637253726072b052b271b071a051a1b071b072a032a0ba70b370a2702170b310531031b7a0b7b0a772b5b1a571a5a175b3a2a372b052b271a051a1b071b072a032707210a0b7b0a772b571a5a172b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75 box30328_0_gram114_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x876087308630763063b860b880b68675876587b380a3a8738073a8536572a372637253726072b052b271b071a051a1b071b072a032a0ba70b370a2702170b310531031b7a0b7b0a772b5b1a5 box30328_0_gram114_run32_eq (box30328_0_gram114_run64_eq))

def box30328_0_gram114 : Tree 12 := .close 70 0x876087308630763063b860b880b68675876587b380a3a8738073a8536572a372637253726072b052b271b071a051a1b071b072a032a0ba70b370a2702170b310531031b7a0b7b0a772b5b1a571a5a175b3a2a372b052b271a051a1b071b072a032707210a0b7b0a772b571a5a172b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_0_gram114_checked : box30328_0_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram113_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram114_run (by decide +kernel)

private def box30328_0_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram113_right.bind (run row30328Orientation.signs 12 0x52b0b2a0b0a7a075a051a120a0b7b052b210b0a7a0b5ba75))).map Grid.toRows)
private def box30328_0_gram115_run0 : Option (Grid 12) := box30328_0_gram115_run0Rows.map Grid.ofRows
private theorem box30328_0_gram115_run0_eq : (box30328_0_gram113_right.bind (run row30328Orientation.signs 12 0x52b0b2a0b0a7a075a051a120a0b7b052b210b0a7a0b5ba75)) = box30328_0_gram115_run0 := by decide +kernel

private theorem box30328_0_gram115_run : box30328_0_gram113_right.bind (run row30328Orientation.signs 12 0x52b0b2a0b0a7a075a051a120a0b7b052b210b0a7a0b5ba75) = box30328_0_gram115_run0 :=
  box30328_0_gram115_run0_eq

def box30328_0_gram115 : Tree 12 := .close 12 0x52b0b2a0b0a7a075a051a120a0b7b052b210b0a7a0b5ba75
private theorem box30328_0_gram115_checked : box30328_0_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram113_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram115_run (by decide +kernel)

def box30328_0_gram113 : Tree 12 := .split 3 0xb052b2512150 5 7 (-134414407414795) box30328_0_gram114 box30328_0_gram115
private theorem box30328_0_gram113_checked : box30328_0_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram109_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram113_run box30328_0_gram113_left_eq box30328_0_gram113_right_eq box30328_0_gram114_checked box30328_0_gram115_checked

def box30328_0_gram109 : Tree 12 := .split 1 0xa073 0 5 (132586579960203) box30328_0_gram110 box30328_0_gram113
private theorem box30328_0_gram109_checked : box30328_0_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram101_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram109_run box30328_0_gram109_left_eq box30328_0_gram109_right_eq box30328_0_gram110_checked box30328_0_gram113_checked

def box30328_0_gram101 : Tree 12 := .split 2 0xa1b5ba75 0 7 (84995899205686) box30328_0_gram102 box30328_0_gram109
theorem box30328_0_gram101_checked : box30328_0_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram87_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram101_run box30328_0_gram101_left_eq box30328_0_gram101_right_eq box30328_0_gram102_checked box30328_0_gram109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
