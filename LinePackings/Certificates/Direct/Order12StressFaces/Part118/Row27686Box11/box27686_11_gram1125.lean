module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1027_right.bind (run row27686Orientation.signs 6 0x54a1a471a17575a375a1a351))).map Grid.toRows)
private def box27686_11_gram1125_run0 : Option (Grid 12) := box27686_11_gram1125_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1125_run0_eq : (box27686_11_gram1027_right.bind (run row27686Orientation.signs 6 0x54a1a471a17575a375a1a351)) = box27686_11_gram1125_run0 := by decide +kernel

private theorem box27686_11_gram1125_run : box27686_11_gram1027_right.bind (run row27686Orientation.signs 6 0x54a1a471a17575a375a1a351) = box27686_11_gram1125_run0 :=
  box27686_11_gram1125_run0_eq

private def box27686_11_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1125_run0 0 0 3 7 (85926422635378) false).map Grid.toRows)
private def box27686_11_gram1125_left : Option (Grid 12) := box27686_11_gram1125_leftRows.map Grid.ofRows
private theorem box27686_11_gram1125_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1125_run0 0 0 3 7 (85926422635378) false = box27686_11_gram1125_left := by decide +kernel

private def box27686_11_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1125_run0 0 0 3 7 (85926422635378) true).map Grid.toRows)
private def box27686_11_gram1125_right : Option (Grid 12) := box27686_11_gram1125_rightRows.map Grid.ofRows
private theorem box27686_11_gram1125_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1125_run0 0 0 3 7 (85926422635378) true = box27686_11_gram1125_right := by decide +kernel

private def box27686_11_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1125_left.bind (run row27686Orientation.signs 7 0x2130327070a2a031703171a5a273))).map Grid.toRows)
private def box27686_11_gram1126_run0 : Option (Grid 12) := box27686_11_gram1126_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1126_run0_eq : (box27686_11_gram1125_left.bind (run row27686Orientation.signs 7 0x2130327070a2a031703171a5a273)) = box27686_11_gram1126_run0 := by decide +kernel

private theorem box27686_11_gram1126_run : box27686_11_gram1125_left.bind (run row27686Orientation.signs 7 0x2130327070a2a031703171a5a273) = box27686_11_gram1126_run0 :=
  box27686_11_gram1126_run0_eq

private def box27686_11_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1126_run0 0 0 1 7 (-45136416321424) false).map Grid.toRows)
private def box27686_11_gram1126_left : Option (Grid 12) := box27686_11_gram1126_leftRows.map Grid.ofRows
private theorem box27686_11_gram1126_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1126_run0 0 0 1 7 (-45136416321424) false = box27686_11_gram1126_left := by decide +kernel

private def box27686_11_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1126_run0 0 0 1 7 (-45136416321424) true).map Grid.toRows)
private def box27686_11_gram1126_right : Option (Grid 12) := box27686_11_gram1126_rightRows.map Grid.ofRows
private theorem box27686_11_gram1126_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1126_run0 0 0 1 7 (-45136416321424) true = box27686_11_gram1126_right := by decide +kernel

private def box27686_11_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1126_left.bind (run row27686Orientation.signs 9 0x32a0a27332a0a273327032a7a072a3717031))).map Grid.toRows)
private def box27686_11_gram1127_run0 : Option (Grid 12) := box27686_11_gram1127_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1127_run0_eq : (box27686_11_gram1126_left.bind (run row27686Orientation.signs 9 0x32a0a27332a0a273327032a7a072a3717031)) = box27686_11_gram1127_run0 := by decide +kernel

private theorem box27686_11_gram1127_run : box27686_11_gram1126_left.bind (run row27686Orientation.signs 9 0x32a0a27332a0a273327032a7a072a3717031) = box27686_11_gram1127_run0 :=
  box27686_11_gram1127_run0_eq

private def box27686_11_gram1127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1127_run0 0 0 1 10 (173978273163980) false).map Grid.toRows)
private def box27686_11_gram1127_left : Option (Grid 12) := box27686_11_gram1127_leftRows.map Grid.ofRows
private theorem box27686_11_gram1127_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1127_run0 0 0 1 10 (173978273163980) false = box27686_11_gram1127_left := by decide +kernel

private def box27686_11_gram1127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1127_run0 0 0 1 10 (173978273163980) true).map Grid.toRows)
private def box27686_11_gram1127_right : Option (Grid 12) := box27686_11_gram1127_rightRows.map Grid.ofRows
private theorem box27686_11_gram1127_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1127_run0 0 0 1 10 (173978273163980) true = box27686_11_gram1127_right := by decide +kernel

private def box27686_11_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1127_left.bind (run row27686Orientation.signs 31 0x21a7a273321021a7a2732130321021a7a273321021a7a2732130321021a7a273321021a7a2732130321021a7a273321021a7a2732130321021a7a2732130))).map Grid.toRows)
private def box27686_11_gram1128_run0 : Option (Grid 12) := box27686_11_gram1128_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1128_run0_eq : (box27686_11_gram1127_left.bind (run row27686Orientation.signs 31 0x21a7a273321021a7a2732130321021a7a273321021a7a2732130321021a7a273321021a7a2732130321021a7a273321021a7a2732130321021a7a2732130)) = box27686_11_gram1128_run0 := by decide +kernel

private theorem box27686_11_gram1128_run : box27686_11_gram1127_left.bind (run row27686Orientation.signs 31 0x21a7a273321021a7a2732130321021a7a273321021a7a2732130321021a7a273321021a7a2732130321021a7a273321021a7a2732130321021a7a2732130) = box27686_11_gram1128_run0 :=
  box27686_11_gram1128_run0_eq

private def box27686_11_gram1128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1128_run0 0 0 3 7 (73918615040905) false).map Grid.toRows)
private def box27686_11_gram1128_left : Option (Grid 12) := box27686_11_gram1128_leftRows.map Grid.ofRows
private theorem box27686_11_gram1128_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1128_run0 0 0 3 7 (73918615040905) false = box27686_11_gram1128_left := by decide +kernel

private def box27686_11_gram1128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1128_run0 0 0 3 7 (73918615040905) true).map Grid.toRows)
private def box27686_11_gram1128_right : Option (Grid 12) := box27686_11_gram1128_rightRows.map Grid.ofRows
private theorem box27686_11_gram1128_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1128_run0 0 0 3 7 (73918615040905) true = box27686_11_gram1128_right := by decide +kernel

private def box27686_11_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1128_left.bind (run row27686Orientation.signs 17 0x321032a721a7a273a372a3212130321021a7a27332a0213032a7a273a072a3717031))).map Grid.toRows)
private def box27686_11_gram1129_run0 : Option (Grid 12) := box27686_11_gram1129_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1129_run0_eq : (box27686_11_gram1128_left.bind (run row27686Orientation.signs 17 0x321032a721a7a273a372a3212130321021a7a27332a0213032a7a273a072a3717031)) = box27686_11_gram1129_run0 := by decide +kernel

private theorem box27686_11_gram1129_run : box27686_11_gram1128_left.bind (run row27686Orientation.signs 17 0x321032a721a7a273a372a3212130321021a7a27332a0213032a7a273a072a3717031) = box27686_11_gram1129_run0 :=
  box27686_11_gram1129_run0_eq

def box27686_11_gram1129 : Tree 12 := .close 17 0x321032a721a7a273a372a3212130321021a7a27332a0213032a7a273a072a3717031
private theorem box27686_11_gram1129_checked : box27686_11_gram1129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1128_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1129_run (by decide +kernel)

private def box27686_11_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1128_right.bind (run row27686Orientation.signs 18 0x321032a721a7a273a3723271a32132a02130321032a721a7a273a072a371703121303210))).map Grid.toRows)
private def box27686_11_gram1130_run0 : Option (Grid 12) := box27686_11_gram1130_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1130_run0_eq : (box27686_11_gram1128_right.bind (run row27686Orientation.signs 18 0x321032a721a7a273a3723271a32132a02130321032a721a7a273a072a371703121303210)) = box27686_11_gram1130_run0 := by decide +kernel

private theorem box27686_11_gram1130_run : box27686_11_gram1128_right.bind (run row27686Orientation.signs 18 0x321032a721a7a273a3723271a32132a02130321032a721a7a273a072a371703121303210) = box27686_11_gram1130_run0 :=
  box27686_11_gram1130_run0_eq

def box27686_11_gram1130 : Tree 12 := .close 18 0x321032a721a7a273a3723271a32132a02130321032a721a7a273a072a371703121303210
private theorem box27686_11_gram1130_checked : box27686_11_gram1130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1128_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1130_run (by decide +kernel)

def box27686_11_gram1128 : Tree 12 := .split 31 0x21a7a273321021a7a2732130321021a7a273321021a7a2732130321021a7a273321021a7a2732130321021a7a273321021a7a2732130321021a7a2732130 3 7 (73918615040905) box27686_11_gram1129 box27686_11_gram1130
private theorem box27686_11_gram1128_checked : box27686_11_gram1128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1127_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1128_run box27686_11_gram1128_left_eq box27686_11_gram1128_right_eq box27686_11_gram1129_checked box27686_11_gram1130_checked

private def box27686_11_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1127_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_11_gram1131_run0 : Option (Grid 12) := box27686_11_gram1131_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1131_run0_eq : (box27686_11_gram1127_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_11_gram1131_run0 := by decide +kernel

private theorem box27686_11_gram1131_run : box27686_11_gram1127_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_11_gram1131_run0 :=
  box27686_11_gram1131_run0_eq

def box27686_11_gram1131 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_11_gram1131_checked : box27686_11_gram1131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1127_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1131_run (by decide +kernel)

def box27686_11_gram1127 : Tree 12 := .split 9 0x32a0a27332a0a273327032a7a072a3717031 1 10 (173978273163980) box27686_11_gram1128 box27686_11_gram1131
private theorem box27686_11_gram1127_checked : box27686_11_gram1127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1126_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1127_run box27686_11_gram1127_left_eq box27686_11_gram1127_right_eq box27686_11_gram1128_checked box27686_11_gram1131_checked

private def box27686_11_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1126_right.bind (run row27686Orientation.signs 9 0x21a7a27332712130321032a721a7a273a371))).map Grid.toRows)
private def box27686_11_gram1132_run0 : Option (Grid 12) := box27686_11_gram1132_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1132_run0_eq : (box27686_11_gram1126_right.bind (run row27686Orientation.signs 9 0x21a7a27332712130321032a721a7a273a371)) = box27686_11_gram1132_run0 := by decide +kernel

private theorem box27686_11_gram1132_run : box27686_11_gram1126_right.bind (run row27686Orientation.signs 9 0x21a7a27332712130321032a721a7a273a371) = box27686_11_gram1132_run0 :=
  box27686_11_gram1132_run0_eq

def box27686_11_gram1132 : Tree 12 := .close 9 0x21a7a27332712130321032a721a7a273a371
private theorem box27686_11_gram1132_checked : box27686_11_gram1132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1126_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1132_run (by decide +kernel)

def box27686_11_gram1126 : Tree 12 := .split 7 0x2130327070a2a031703171a5a273 1 7 (-45136416321424) box27686_11_gram1127 box27686_11_gram1132
private theorem box27686_11_gram1126_checked : box27686_11_gram1126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1125_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1126_run box27686_11_gram1126_left_eq box27686_11_gram1126_right_eq box27686_11_gram1127_checked box27686_11_gram1132_checked

private def box27686_11_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1125_right.bind (run row27686Orientation.signs 32 0xa372a3212130321032a721a7a273a372a35153212130321021a7a2732130321021a7a2735273213032102130321032a7a35153412130321054a12130321032a7a17575a3a3515341213043a732a7a273))).map Grid.toRows)
private def box27686_11_gram1133_run0 : Option (Grid 12) := box27686_11_gram1133_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1133_run0_eq : (box27686_11_gram1125_right.bind (run row27686Orientation.signs 32 0xa372a3212130321032a721a7a273a372a35153212130321021a7a2732130321021a7a2735273213032102130321032a7a35153412130321054a12130321032a7a17575a3a3515341213043a732a7a273)) = box27686_11_gram1133_run0 := by decide +kernel

private def box27686_11_gram1133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1133_run0.bind (run row27686Orientation.signs 8 0xa372a3212130321032a721a7a273a372))).map Grid.toRows)
private def box27686_11_gram1133_run32 : Option (Grid 12) := box27686_11_gram1133_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1133_run32_eq : (box27686_11_gram1133_run0.bind (run row27686Orientation.signs 8 0xa372a3212130321032a721a7a273a372)) = box27686_11_gram1133_run32 := by decide +kernel

private theorem box27686_11_gram1133_run : box27686_11_gram1125_right.bind (run row27686Orientation.signs 40 0xa372a3212130321032a721a7a273a372a35153212130321021a7a2732130321021a7a2735273213032102130321032a7a35153412130321054a12130321032a7a17575a3a3515341213043a732a7a273) = box27686_11_gram1133_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa372a3212130321032a721a7a273a372a35153212130321021a7a2732130321021a7a2735273213032102130321032a7a35153412130321054a12130321032a7a17575a3a3515341213043a732a7a273 box27686_11_gram1133_run0_eq (box27686_11_gram1133_run32_eq)

def box27686_11_gram1133 : Tree 12 := .close 40 0xa372a3212130321032a721a7a273a372a35153212130321021a7a2732130321021a7a2735273213032102130321032a7a35153412130321054a12130321032a7a17575a3a3515341213043a732a7a273
private theorem box27686_11_gram1133_checked : box27686_11_gram1133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1125_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1133_run (by decide +kernel)

def box27686_11_gram1125 : Tree 12 := .split 6 0x54a1a471a17575a375a1a351 3 7 (85926422635378) box27686_11_gram1126 box27686_11_gram1133
theorem box27686_11_gram1125_checked : box27686_11_gram1125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1027_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1125_run box27686_11_gram1125_left_eq box27686_11_gram1125_right_eq box27686_11_gram1126_checked box27686_11_gram1133_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
