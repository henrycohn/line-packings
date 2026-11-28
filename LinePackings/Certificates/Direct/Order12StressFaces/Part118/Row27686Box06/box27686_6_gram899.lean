module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram829_right.bind (run row27686Orientation.signs 7 0x54a1a4715471a17575a375a1a351))).map Grid.toRows)
private def box27686_6_gram899_run0 : Option (Grid 12) := box27686_6_gram899_run0Rows.map Grid.ofRows
private theorem box27686_6_gram899_run0_eq : (box27686_6_gram829_right.bind (run row27686Orientation.signs 7 0x54a1a4715471a17575a375a1a351)) = box27686_6_gram899_run0 := by decide +kernel

private theorem box27686_6_gram899_run : box27686_6_gram829_right.bind (run row27686Orientation.signs 7 0x54a1a4715471a17575a375a1a351) = box27686_6_gram899_run0 :=
  box27686_6_gram899_run0_eq

private def box27686_6_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram899_run0 0 0 3 7 (84315997921454) false).map Grid.toRows)
private def box27686_6_gram899_left : Option (Grid 12) := box27686_6_gram899_leftRows.map Grid.ofRows
private theorem box27686_6_gram899_left_eq : splitChild? row27686Orientation.signs box27686_6_gram899_run0 0 0 3 7 (84315997921454) false = box27686_6_gram899_left := by decide +kernel

private def box27686_6_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram899_run0 0 0 3 7 (84315997921454) true).map Grid.toRows)
private def box27686_6_gram899_right : Option (Grid 12) := box27686_6_gram899_rightRows.map Grid.ofRows
private theorem box27686_6_gram899_right_eq : splitChild? row27686Orientation.signs box27686_6_gram899_run0 0 0 3 7 (84315997921454) true = box27686_6_gram899_right := by decide +kernel

private def box27686_6_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram899_left.bind (run row27686Orientation.signs 10 0xa27332a0a273a072a0317031327071a575a37031))).map Grid.toRows)
private def box27686_6_gram900_run0 : Option (Grid 12) := box27686_6_gram900_run0Rows.map Grid.ofRows
private theorem box27686_6_gram900_run0_eq : (box27686_6_gram899_left.bind (run row27686Orientation.signs 10 0xa27332a0a273a072a0317031327071a575a37031)) = box27686_6_gram900_run0 := by decide +kernel

private theorem box27686_6_gram900_run : box27686_6_gram899_left.bind (run row27686Orientation.signs 10 0xa27332a0a273a072a0317031327071a575a37031) = box27686_6_gram900_run0 :=
  box27686_6_gram900_run0_eq

private def box27686_6_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram900_run0 0 0 1 7 (-42926872686104) false).map Grid.toRows)
private def box27686_6_gram900_left : Option (Grid 12) := box27686_6_gram900_leftRows.map Grid.ofRows
private theorem box27686_6_gram900_left_eq : splitChild? row27686Orientation.signs box27686_6_gram900_run0 0 0 1 7 (-42926872686104) false = box27686_6_gram900_left := by decide +kernel

private def box27686_6_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram900_run0 0 0 1 7 (-42926872686104) true).map Grid.toRows)
private def box27686_6_gram900_right : Option (Grid 12) := box27686_6_gram900_rightRows.map Grid.ofRows
private theorem box27686_6_gram900_right_eq : splitChild? row27686Orientation.signs box27686_6_gram900_run0 0 0 1 7 (-42926872686104) true = box27686_6_gram900_right := by decide +kernel

private def box27686_6_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram900_left.bind (run row27686Orientation.signs 4 0x32a0a072a3717031))).map Grid.toRows)
private def box27686_6_gram901_run0 : Option (Grid 12) := box27686_6_gram901_run0Rows.map Grid.ofRows
private theorem box27686_6_gram901_run0_eq : (box27686_6_gram900_left.bind (run row27686Orientation.signs 4 0x32a0a072a3717031)) = box27686_6_gram901_run0 := by decide +kernel

private theorem box27686_6_gram901_run : box27686_6_gram900_left.bind (run row27686Orientation.signs 4 0x32a0a072a3717031) = box27686_6_gram901_run0 :=
  box27686_6_gram901_run0_eq

private def box27686_6_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram901_run0 0 0 1 10 (172572256631853) false).map Grid.toRows)
private def box27686_6_gram901_left : Option (Grid 12) := box27686_6_gram901_leftRows.map Grid.ofRows
private theorem box27686_6_gram901_left_eq : splitChild? row27686Orientation.signs box27686_6_gram901_run0 0 0 1 10 (172572256631853) false = box27686_6_gram901_left := by decide +kernel

private def box27686_6_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram901_run0 0 0 1 10 (172572256631853) true).map Grid.toRows)
private def box27686_6_gram901_right : Option (Grid 12) := box27686_6_gram901_rightRows.map Grid.ofRows
private theorem box27686_6_gram901_right_eq : splitChild? row27686Orientation.signs box27686_6_gram901_run0 0 0 1 10 (172572256631853) true = box27686_6_gram901_right := by decide +kernel

private def box27686_6_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram901_left.bind (run row27686Orientation.signs 9 0x32a0a27332a0a0515031a2735073537175a1))).map Grid.toRows)
private def box27686_6_gram902_run0 : Option (Grid 12) := box27686_6_gram902_run0Rows.map Grid.ofRows
private theorem box27686_6_gram902_run0_eq : (box27686_6_gram901_left.bind (run row27686Orientation.signs 9 0x32a0a27332a0a0515031a2735073537175a1)) = box27686_6_gram902_run0 := by decide +kernel

private theorem box27686_6_gram902_run : box27686_6_gram901_left.bind (run row27686Orientation.signs 9 0x32a0a27332a0a0515031a2735073537175a1) = box27686_6_gram902_run0 :=
  box27686_6_gram902_run0_eq

private def box27686_6_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram902_run0 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram902_left : Option (Grid 12) := box27686_6_gram902_leftRows.map Grid.ofRows
private theorem box27686_6_gram902_left_eq : splitChild? row27686Orientation.signs box27686_6_gram902_run0 0 0 3 7 (72239506832321) false = box27686_6_gram902_left := by decide +kernel

private def box27686_6_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram902_run0 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram902_right : Option (Grid 12) := box27686_6_gram902_rightRows.map Grid.ofRows
private theorem box27686_6_gram902_right_eq : splitChild? row27686Orientation.signs box27686_6_gram902_run0 0 0 3 7 (72239506832321) true = box27686_6_gram902_right := by decide +kernel

private def box27686_6_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram902_left.bind (run row27686Orientation.signs 22 0x10a3a372a072a32170212130321032a721a7a273a372a32132a02130321032a721a7a2732173a072a3717031))).map Grid.toRows)
private def box27686_6_gram903_run0 : Option (Grid 12) := box27686_6_gram903_run0Rows.map Grid.ofRows
private theorem box27686_6_gram903_run0_eq : (box27686_6_gram902_left.bind (run row27686Orientation.signs 22 0x10a3a372a072a32170212130321032a721a7a273a372a32132a02130321032a721a7a2732173a072a3717031)) = box27686_6_gram903_run0 := by decide +kernel

private theorem box27686_6_gram903_run : box27686_6_gram902_left.bind (run row27686Orientation.signs 22 0x10a3a372a072a32170212130321032a721a7a273a372a32132a02130321032a721a7a2732173a072a3717031) = box27686_6_gram903_run0 :=
  box27686_6_gram903_run0_eq

def box27686_6_gram903 : Tree 12 := .close 22 0x10a3a372a072a32170212130321032a721a7a273a372a32132a02130321032a721a7a2732173a072a3717031
private theorem box27686_6_gram903_checked : box27686_6_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram902_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram903_run (by decide +kernel)

private def box27686_6_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram902_right.bind (run row27686Orientation.signs 12 0x321032a721a7a273a372a3212130321032a721a7a2732173))).map Grid.toRows)
private def box27686_6_gram904_run0 : Option (Grid 12) := box27686_6_gram904_run0Rows.map Grid.ofRows
private theorem box27686_6_gram904_run0_eq : (box27686_6_gram902_right.bind (run row27686Orientation.signs 12 0x321032a721a7a273a372a3212130321032a721a7a2732173)) = box27686_6_gram904_run0 := by decide +kernel

private theorem box27686_6_gram904_run : box27686_6_gram902_right.bind (run row27686Orientation.signs 12 0x321032a721a7a273a372a3212130321032a721a7a2732173) = box27686_6_gram904_run0 :=
  box27686_6_gram904_run0_eq

def box27686_6_gram904 : Tree 12 := .close 12 0x321032a721a7a273a372a3212130321032a721a7a2732173
private theorem box27686_6_gram904_checked : box27686_6_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram902_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram904_run (by decide +kernel)

def box27686_6_gram902 : Tree 12 := .split 9 0x32a0a27332a0a0515031a2735073537175a1 3 7 (72239506832321) box27686_6_gram903 box27686_6_gram904
private theorem box27686_6_gram902_checked : box27686_6_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram901_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram902_run box27686_6_gram902_left_eq box27686_6_gram902_right_eq box27686_6_gram903_checked box27686_6_gram904_checked

private def box27686_6_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram901_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_6_gram905_run0 : Option (Grid 12) := box27686_6_gram905_run0Rows.map Grid.ofRows
private theorem box27686_6_gram905_run0_eq : (box27686_6_gram901_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_6_gram905_run0 := by decide +kernel

private theorem box27686_6_gram905_run : box27686_6_gram901_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_6_gram905_run0 :=
  box27686_6_gram905_run0_eq

def box27686_6_gram905 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_6_gram905_checked : box27686_6_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram901_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram905_run (by decide +kernel)

def box27686_6_gram901 : Tree 12 := .split 4 0x32a0a072a3717031 1 10 (172572256631853) box27686_6_gram902 box27686_6_gram905
private theorem box27686_6_gram901_checked : box27686_6_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram900_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram901_run box27686_6_gram901_left_eq box27686_6_gram901_right_eq box27686_6_gram902_checked box27686_6_gram905_checked

private def box27686_6_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram900_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a37132a0))).map Grid.toRows)
private def box27686_6_gram906_run0 : Option (Grid 12) := box27686_6_gram906_run0Rows.map Grid.ofRows
private theorem box27686_6_gram906_run0_eq : (box27686_6_gram900_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a37132a0)) = box27686_6_gram906_run0 := by decide +kernel

private theorem box27686_6_gram906_run : box27686_6_gram900_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a37132a0) = box27686_6_gram906_run0 :=
  box27686_6_gram906_run0_eq

def box27686_6_gram906 : Tree 12 := .close 6 0x312032a721a7a273a37132a0
private theorem box27686_6_gram906_checked : box27686_6_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram900_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram906_run (by decide +kernel)

def box27686_6_gram900 : Tree 12 := .split 10 0xa27332a0a273a072a0317031327071a575a37031 1 7 (-42926872686104) box27686_6_gram901 box27686_6_gram906
private theorem box27686_6_gram900_checked : box27686_6_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram899_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram900_run box27686_6_gram900_left_eq box27686_6_gram900_right_eq box27686_6_gram901_checked box27686_6_gram906_checked

private def box27686_6_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram899_right.bind (run row27686Orientation.signs 32 0xa372a2414231a421a3212130321042a732a721a7a17575a3a273a372a471a35153212130321021a771a5a175a273527332712130321032a775a3a3515341213043a732a7a273))).map Grid.toRows)
private def box27686_6_gram907_run0 : Option (Grid 12) := box27686_6_gram907_run0Rows.map Grid.ofRows
private theorem box27686_6_gram907_run0_eq : (box27686_6_gram899_right.bind (run row27686Orientation.signs 32 0xa372a2414231a421a3212130321042a732a721a7a17575a3a273a372a471a35153212130321021a771a5a175a273527332712130321032a775a3a3515341213043a732a7a273)) = box27686_6_gram907_run0 := by decide +kernel

private def box27686_6_gram907_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram907_run0.bind (run row27686Orientation.signs 3 0xa372a2414231))).map Grid.toRows)
private def box27686_6_gram907_run32 : Option (Grid 12) := box27686_6_gram907_run32Rows.map Grid.ofRows
private theorem box27686_6_gram907_run32_eq : (box27686_6_gram907_run0.bind (run row27686Orientation.signs 3 0xa372a2414231)) = box27686_6_gram907_run32 := by decide +kernel

private theorem box27686_6_gram907_run : box27686_6_gram899_right.bind (run row27686Orientation.signs 35 0xa372a2414231a421a3212130321042a732a721a7a17575a3a273a372a471a35153212130321021a771a5a175a273527332712130321032a775a3a3515341213043a732a7a273) = box27686_6_gram907_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa372a2414231a421a3212130321042a732a721a7a17575a3a273a372a471a35153212130321021a771a5a175a273527332712130321032a775a3a3515341213043a732a7a273 box27686_6_gram907_run0_eq (box27686_6_gram907_run32_eq)

def box27686_6_gram907 : Tree 12 := .close 35 0xa372a2414231a421a3212130321042a732a721a7a17575a3a273a372a471a35153212130321021a771a5a175a273527332712130321032a775a3a3515341213043a732a7a273
private theorem box27686_6_gram907_checked : box27686_6_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram899_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram907_run (by decide +kernel)

def box27686_6_gram899 : Tree 12 := .split 7 0x54a1a4715471a17575a375a1a351 3 7 (84315997921454) box27686_6_gram900 box27686_6_gram907
theorem box27686_6_gram899_checked : box27686_6_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram829_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram899_run box27686_6_gram899_left_eq box27686_6_gram899_right_eq box27686_6_gram900_checked box27686_6_gram907_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
