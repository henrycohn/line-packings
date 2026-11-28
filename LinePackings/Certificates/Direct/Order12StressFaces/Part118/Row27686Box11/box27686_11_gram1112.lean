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
private def box27686_11_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1082_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_11_gram1112_run0 : Option (Grid 12) := box27686_11_gram1112_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1112_run0_eq : (box27686_11_gram1082_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_11_gram1112_run0 := by decide +kernel

private theorem box27686_11_gram1112_run : box27686_11_gram1082_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_11_gram1112_run0 :=
  box27686_11_gram1112_run0_eq

private def box27686_11_gram1112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1112_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram1112_left : Option (Grid 12) := box27686_11_gram1112_leftRows.map Grid.ofRows
private theorem box27686_11_gram1112_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1112_run0 0 0 1 10 (136074157382387) false = box27686_11_gram1112_left := by decide +kernel

private def box27686_11_gram1112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1112_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram1112_right : Option (Grid 12) := box27686_11_gram1112_rightRows.map Grid.ofRows
private theorem box27686_11_gram1112_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1112_run0 0 0 1 10 (136074157382387) true = box27686_11_gram1112_right := by decide +kernel

private def box27686_11_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1112_left.bind (run row27686Orientation.signs 2 0x54a1a471))).map Grid.toRows)
private def box27686_11_gram1113_run0 : Option (Grid 12) := box27686_11_gram1113_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1113_run0_eq : (box27686_11_gram1112_left.bind (run row27686Orientation.signs 2 0x54a1a471)) = box27686_11_gram1113_run0 := by decide +kernel

private theorem box27686_11_gram1113_run : box27686_11_gram1112_left.bind (run row27686Orientation.signs 2 0x54a1a471) = box27686_11_gram1113_run0 :=
  box27686_11_gram1113_run0_eq

private def box27686_11_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1113_run0 0 0 3 7 (97934230229851) false).map Grid.toRows)
private def box27686_11_gram1113_left : Option (Grid 12) := box27686_11_gram1113_leftRows.map Grid.ofRows
private theorem box27686_11_gram1113_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1113_run0 0 0 3 7 (97934230229851) false = box27686_11_gram1113_left := by decide +kernel

private def box27686_11_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1113_run0 0 0 3 7 (97934230229851) true).map Grid.toRows)
private def box27686_11_gram1113_right : Option (Grid 12) := box27686_11_gram1113_rightRows.map Grid.ofRows
private theorem box27686_11_gram1113_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1113_run0 0 0 3 7 (97934230229851) true = box27686_11_gram1113_right := by decide +kernel

private def box27686_11_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1113_left.bind (run row27686Orientation.signs 7 0x21303270923043a7a273a3717031))).map Grid.toRows)
private def box27686_11_gram1114_run0 : Option (Grid 12) := box27686_11_gram1114_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1114_run0_eq : (box27686_11_gram1113_left.bind (run row27686Orientation.signs 7 0x21303270923043a7a273a3717031)) = box27686_11_gram1114_run0 := by decide +kernel

private theorem box27686_11_gram1114_run : box27686_11_gram1113_left.bind (run row27686Orientation.signs 7 0x21303270923043a7a273a3717031) = box27686_11_gram1114_run0 :=
  box27686_11_gram1114_run0_eq

private def box27686_11_gram1114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1114_run0 0 0 1 7 (-31178645585804) false).map Grid.toRows)
private def box27686_11_gram1114_left : Option (Grid 12) := box27686_11_gram1114_leftRows.map Grid.ofRows
private theorem box27686_11_gram1114_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1114_run0 0 0 1 7 (-31178645585804) false = box27686_11_gram1114_left := by decide +kernel

private def box27686_11_gram1114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1114_run0 0 0 1 7 (-31178645585804) true).map Grid.toRows)
private def box27686_11_gram1114_right : Option (Grid 12) := box27686_11_gram1114_rightRows.map Grid.ofRows
private theorem box27686_11_gram1114_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1114_run0 0 0 1 7 (-31178645585804) true = box27686_11_gram1114_right := by decide +kernel

private def box27686_11_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1114_left.bind (run row27686Orientation.signs 8 0x4031327087a3a072a371437170316320))).map Grid.toRows)
private def box27686_11_gram1115_run0 : Option (Grid 12) := box27686_11_gram1115_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1115_run0_eq : (box27686_11_gram1114_left.bind (run row27686Orientation.signs 8 0x4031327087a3a072a371437170316320)) = box27686_11_gram1115_run0 := by decide +kernel

private theorem box27686_11_gram1115_run : box27686_11_gram1114_left.bind (run row27686Orientation.signs 8 0x4031327087a3a072a371437170316320) = box27686_11_gram1115_run0 :=
  box27686_11_gram1115_run0_eq

private def box27686_11_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1115_run0 0 0 1 10 (124419100516100) false).map Grid.toRows)
private def box27686_11_gram1115_left : Option (Grid 12) := box27686_11_gram1115_leftRows.map Grid.ofRows
private theorem box27686_11_gram1115_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1115_run0 0 0 1 10 (124419100516100) false = box27686_11_gram1115_left := by decide +kernel

private def box27686_11_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1115_run0 0 0 1 10 (124419100516100) true).map Grid.toRows)
private def box27686_11_gram1115_right : Option (Grid 12) := box27686_11_gram1115_rightRows.map Grid.ofRows
private theorem box27686_11_gram1115_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1115_run0 0 0 1 10 (124419100516100) true = box27686_11_gram1115_right := by decide +kernel

private def box27686_11_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1115_left.bind (run row27686Orientation.signs 10 0x54719541984084a743a7807387a175a1a471a371))).map Grid.toRows)
private def box27686_11_gram1116_run0 : Option (Grid 12) := box27686_11_gram1116_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1116_run0_eq : (box27686_11_gram1115_left.bind (run row27686Orientation.signs 10 0x54719541984084a743a7807387a175a1a471a371)) = box27686_11_gram1116_run0 := by decide +kernel

private theorem box27686_11_gram1116_run : box27686_11_gram1115_left.bind (run row27686Orientation.signs 10 0x54719541984084a743a7807387a175a1a471a371) = box27686_11_gram1116_run0 :=
  box27686_11_gram1116_run0_eq

private def box27686_11_gram1116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1116_run0 0 0 3 7 (91930326432614) false).map Grid.toRows)
private def box27686_11_gram1116_left : Option (Grid 12) := box27686_11_gram1116_leftRows.map Grid.ofRows
private theorem box27686_11_gram1116_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1116_run0 0 0 3 7 (91930326432614) false = box27686_11_gram1116_left := by decide +kernel

private def box27686_11_gram1116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1116_run0 0 0 3 7 (91930326432614) true).map Grid.toRows)
private def box27686_11_gram1116_right : Option (Grid 12) := box27686_11_gram1116_rightRows.map Grid.ofRows
private theorem box27686_11_gram1116_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1116_run0 0 0 3 7 (91930326432614) true = box27686_11_gram1116_right := by decide +kernel

private def box27686_11_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1116_left.bind (run row27686Orientation.signs 32 0x409898b696759753867195719541762184a09840213021a761a581939783a2738073a653914376929672635287a1403184a092a032a0a9409840632043a732a7849381939783a2735273a0738073975395439143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_11_gram1117_run0 : Option (Grid 12) := box27686_11_gram1117_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1117_run0_eq : (box27686_11_gram1116_left.bind (run row27686Orientation.signs 32 0x409898b696759753867195719541762184a09840213021a761a581939783a2738073a653914376929672635287a1403184a092a032a0a9409840632043a732a7849381939783a2735273a0738073975395439143a0726072a3715371437170313270)) = box27686_11_gram1117_run0 := by decide +kernel

private def box27686_11_gram1117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1117_run0.bind (run row27686Orientation.signs 17 0x409898b696759753867195719541762184a09840213021a761a581939783a2738073))).map Grid.toRows)
private def box27686_11_gram1117_run32 : Option (Grid 12) := box27686_11_gram1117_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1117_run32_eq : (box27686_11_gram1117_run0.bind (run row27686Orientation.signs 17 0x409898b696759753867195719541762184a09840213021a761a581939783a2738073)) = box27686_11_gram1117_run32 := by decide +kernel

private theorem box27686_11_gram1117_run : box27686_11_gram1116_left.bind (run row27686Orientation.signs 49 0x409898b696759753867195719541762184a09840213021a761a581939783a2738073a653914376929672635287a1403184a092a032a0a9409840632043a732a7849381939783a2735273a0738073975395439143a0726072a3715371437170313270) = box27686_11_gram1117_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x409898b696759753867195719541762184a09840213021a761a581939783a2738073a653914376929672635287a1403184a092a032a0a9409840632043a732a7849381939783a2735273a0738073975395439143a0726072a3715371437170313270 box27686_11_gram1117_run0_eq (box27686_11_gram1117_run32_eq)

def box27686_11_gram1117 : Tree 12 := .close 49 0x409898b696759753867195719541762184a09840213021a761a581939783a2738073a653914376929672635287a1403184a092a032a0a9409840632043a732a7849381939783a2735273a0738073975395439143a0726072a3715371437170313270
private theorem box27686_11_gram1117_checked : box27686_11_gram1117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1116_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1117_run (by decide +kernel)

private def box27686_11_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1116_right.bind (run row27686Orientation.signs 32 0x409898b6967586759783857395719541762184a098402130861061a58493217380739753a65391437692635284a092a032a0a940632043a732a787a39783a2735273a073a0726072a37153717031))).map Grid.toRows)
private def box27686_11_gram1118_run0 : Option (Grid 12) := box27686_11_gram1118_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1118_run0_eq : (box27686_11_gram1116_right.bind (run row27686Orientation.signs 32 0x409898b6967586759783857395719541762184a098402130861061a58493217380739753a65391437692635284a092a032a0a940632043a732a787a39783a2735273a073a0726072a37153717031)) = box27686_11_gram1118_run0 := by decide +kernel

private def box27686_11_gram1118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1118_run0.bind (run row27686Orientation.signs 7 0x409898b696758675978385739571))).map Grid.toRows)
private def box27686_11_gram1118_run32 : Option (Grid 12) := box27686_11_gram1118_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1118_run32_eq : (box27686_11_gram1118_run0.bind (run row27686Orientation.signs 7 0x409898b696758675978385739571)) = box27686_11_gram1118_run32 := by decide +kernel

private theorem box27686_11_gram1118_run : box27686_11_gram1116_right.bind (run row27686Orientation.signs 39 0x409898b6967586759783857395719541762184a098402130861061a58493217380739753a65391437692635284a092a032a0a940632043a732a787a39783a2735273a073a0726072a37153717031) = box27686_11_gram1118_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x409898b6967586759783857395719541762184a098402130861061a58493217380739753a65391437692635284a092a032a0a940632043a732a787a39783a2735273a073a0726072a37153717031 box27686_11_gram1118_run0_eq (box27686_11_gram1118_run32_eq)

def box27686_11_gram1118 : Tree 12 := .close 39 0x409898b6967586759783857395719541762184a098402130861061a58493217380739753a65391437692635284a092a032a0a940632043a732a787a39783a2735273a073a0726072a37153717031
private theorem box27686_11_gram1118_checked : box27686_11_gram1118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1116_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1118_run (by decide +kernel)

def box27686_11_gram1116 : Tree 12 := .split 10 0x54719541984084a743a7807387a175a1a471a371 3 7 (91930326432614) box27686_11_gram1117 box27686_11_gram1118
private theorem box27686_11_gram1116_checked : box27686_11_gram1116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1115_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1116_run box27686_11_gram1116_left_eq box27686_11_gram1116_right_eq box27686_11_gram1117_checked box27686_11_gram1118_checked

private def box27686_11_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1115_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696758675637598a387a385a3a983a37286717621a32198a0a9402130321021a761a5a073807397539543857154715371a2719541a621213032a721a761a587a3a27375a1a471a371))).map Grid.toRows)
private def box27686_11_gram1119_run0 : Option (Grid 12) := box27686_11_gram1119_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1119_run0_eq : (box27686_11_gram1115_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696758675637598a387a385a3a983a37286717621a32198a0a9402130321021a761a5a073807397539543857154715371a2719541a621213032a721a761a587a3a27375a1a471a371)) = box27686_11_gram1119_run0 := by decide +kernel

private def box27686_11_gram1119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1119_run0.bind (run row27686Orientation.signs 7 0x63b8b39898b696758675637598a3))).map Grid.toRows)
private def box27686_11_gram1119_run32 : Option (Grid 12) := box27686_11_gram1119_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1119_run32_eq : (box27686_11_gram1119_run0.bind (run row27686Orientation.signs 7 0x63b8b39898b696758675637598a3)) = box27686_11_gram1119_run32 := by decide +kernel

private theorem box27686_11_gram1119_run : box27686_11_gram1115_right.bind (run row27686Orientation.signs 39 0x63b8b39898b696758675637598a387a385a3a983a37286717621a32198a0a9402130321021a761a5a073807397539543857154715371a2719541a621213032a721a761a587a3a27375a1a471a371) = box27686_11_gram1119_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b8b39898b696758675637598a387a385a3a983a37286717621a32198a0a9402130321021a761a5a073807397539543857154715371a2719541a621213032a721a761a587a3a27375a1a471a371 box27686_11_gram1119_run0_eq (box27686_11_gram1119_run32_eq)

def box27686_11_gram1119 : Tree 12 := .close 39 0x63b8b39898b696758675637598a387a385a3a983a37286717621a32198a0a9402130321021a761a5a073807397539543857154715371a2719541a621213032a721a761a587a3a27375a1a471a371
private theorem box27686_11_gram1119_checked : box27686_11_gram1119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1115_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1119_run (by decide +kernel)

def box27686_11_gram1115 : Tree 12 := .split 8 0x4031327087a3a072a371437170316320 1 10 (124419100516100) box27686_11_gram1116 box27686_11_gram1119
private theorem box27686_11_gram1115_checked : box27686_11_gram1115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1114_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1115_run box27686_11_gram1115_left_eq box27686_11_gram1115_right_eq box27686_11_gram1116_checked box27686_11_gram1119_checked

private def box27686_11_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1114_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198a0a94021303210617576212130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a27352739753a372a072954132a097402130321021a7a2739143a0725371a271403132a02130321043a732a721a7a974a273a073a072607287a175a15471a3714371765197417031))).map Grid.toRows)
private def box27686_11_gram1120_run0 : Option (Grid 12) := box27686_11_gram1120_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1120_run0_eq : (box27686_11_gram1114_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198a0a94021303210617576212130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a27352739753a372a072954132a097402130321021a7a2739143a0725371a271403132a02130321043a732a721a7a974a273a073a072607287a175a15471a3714371765197417031)) = box27686_11_gram1120_run0 := by decide +kernel

private def box27686_11_gram1120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1120_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198a0a94021303210617576212130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a27352739753a372))).map Grid.toRows)
private def box27686_11_gram1120_run32 : Option (Grid 12) := box27686_11_gram1120_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1120_run32_eq : (box27686_11_gram1120_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198a0a94021303210617576212130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a27352739753a372)) = box27686_11_gram1120_run32 := by decide +kernel

private def box27686_11_gram1120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1120_run32.bind (run row27686Orientation.signs 3 0x63b996b8b398))).map Grid.toRows)
private def box27686_11_gram1120_run64 : Option (Grid 12) := box27686_11_gram1120_run64Rows.map Grid.ofRows
private theorem box27686_11_gram1120_run64_eq : (box27686_11_gram1120_run32.bind (run row27686Orientation.signs 3 0x63b996b8b398)) = box27686_11_gram1120_run64 := by decide +kernel

private theorem box27686_11_gram1120_run : box27686_11_gram1114_right.bind (run row27686Orientation.signs 67 0x63b996b8b39898b6967563758671762198a0a94021303210617576212130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a27352739753a372a072954132a097402130321021a7a2739143a0725371a271403132a02130321043a732a721a7a974a273a073a072607287a175a15471a3714371765197417031) = box27686_11_gram1120_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x63b996b8b39898b6967563758671762198a0a94021303210617576212130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a27352739753a372a072954132a097402130321021a7a2739143a0725371a271403132a02130321043a732a721a7a974a273a073a072607287a175a15471a3714371765197417031 box27686_11_gram1120_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x63b996b8b39898b6967563758671762198a0a94021303210617576212130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a27352739753a372 box27686_11_gram1120_run32_eq (box27686_11_gram1120_run64_eq))

def box27686_11_gram1120 : Tree 12 := .close 67 0x63b996b8b39898b6967563758671762198a0a94021303210617576212130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a27352739753a372a072954132a097402130321021a7a2739143a0725371a271403132a02130321043a732a721a7a974a273a073a072607287a175a15471a3714371765197417031
private theorem box27686_11_gram1120_checked : box27686_11_gram1120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1114_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1120_run (by decide +kernel)

def box27686_11_gram1114 : Tree 12 := .split 7 0x21303270923043a7a273a3717031 1 7 (-31178645585804) box27686_11_gram1115 box27686_11_gram1120
private theorem box27686_11_gram1114_checked : box27686_11_gram1114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1113_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1114_run box27686_11_gram1114_left_eq box27686_11_gram1114_right_eq box27686_11_gram1115_checked box27686_11_gram1120_checked

private def box27686_11_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1113_right.bind (run row27686Orientation.signs 7 0x3270213043a732a7a273a3717031))).map Grid.toRows)
private def box27686_11_gram1121_run0 : Option (Grid 12) := box27686_11_gram1121_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1121_run0_eq : (box27686_11_gram1113_right.bind (run row27686Orientation.signs 7 0x3270213043a732a7a273a3717031)) = box27686_11_gram1121_run0 := by decide +kernel

private theorem box27686_11_gram1121_run : box27686_11_gram1113_right.bind (run row27686Orientation.signs 7 0x3270213043a732a7a273a3717031) = box27686_11_gram1121_run0 :=
  box27686_11_gram1121_run0_eq

private def box27686_11_gram1121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1121_run0 0 0 1 7 (-31178645585804) false).map Grid.toRows)
private def box27686_11_gram1121_left : Option (Grid 12) := box27686_11_gram1121_leftRows.map Grid.ofRows
private theorem box27686_11_gram1121_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1121_run0 0 0 1 7 (-31178645585804) false = box27686_11_gram1121_left := by decide +kernel

private def box27686_11_gram1121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1121_run0 0 0 1 7 (-31178645585804) true).map Grid.toRows)
private def box27686_11_gram1121_right : Option (Grid 12) := box27686_11_gram1121_rightRows.map Grid.ofRows
private theorem box27686_11_gram1121_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1121_run0 0 0 1 7 (-31178645585804) true = box27686_11_gram1121_right := by decide +kernel

private def box27686_11_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1121_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198a0a9402130321021a761a587a3a0738073a372a271a62121306320321021a761a587a3a3729571a271a62121306120321021a79753a2719541213021a754715371a271403132709740213032a79143a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_11_gram1122_run0 : Option (Grid 12) := box27686_11_gram1122_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1122_run0_eq : (box27686_11_gram1121_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198a0a9402130321021a761a587a3a0738073a372a271a62121306320321021a761a587a3a3729571a271a62121306120321021a79753a2719541213021a754715371a271403132709740213032a79143a072607275a1a471a37143717031)) = box27686_11_gram1122_run0 := by decide +kernel

private def box27686_11_gram1122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1122_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b6967563758671762198a0a9402130321021a761a587a3a0738073a372a271a621213063203210))).map Grid.toRows)
private def box27686_11_gram1122_run32 : Option (Grid 12) := box27686_11_gram1122_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1122_run32_eq : (box27686_11_gram1122_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b6967563758671762198a0a9402130321021a761a587a3a0738073a372a271a621213063203210)) = box27686_11_gram1122_run32 := by decide +kernel

private theorem box27686_11_gram1122_run : box27686_11_gram1121_left.bind (run row27686Orientation.signs 55 0x63b996b8b39898b6967563758671762198a0a9402130321021a761a587a3a0738073a372a271a62121306320321021a761a587a3a3729571a271a62121306120321021a79753a2719541213021a754715371a271403132709740213032a79143a072607275a1a471a37143717031) = box27686_11_gram1122_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63b996b8b39898b6967563758671762198a0a9402130321021a761a587a3a0738073a372a271a62121306320321021a761a587a3a3729571a271a62121306120321021a79753a2719541213021a754715371a271403132709740213032a79143a072607275a1a471a37143717031 box27686_11_gram1122_run0_eq (box27686_11_gram1122_run32_eq)

def box27686_11_gram1122 : Tree 12 := .close 55 0x63b996b8b39898b6967563758671762198a0a9402130321021a761a587a3a0738073a372a271a62121306320321021a761a587a3a3729571a271a62121306120321021a79753a2719541213021a754715371a271403132709740213032a79143a072607275a1a471a37143717031
private theorem box27686_11_gram1122_checked : box27686_11_gram1122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1121_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1122_run (by decide +kernel)

private def box27686_11_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1121_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_11_gram1123_run0 : Option (Grid 12) := box27686_11_gram1123_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1123_run0_eq : (box27686_11_gram1121_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271)) = box27686_11_gram1123_run0 := by decide +kernel

private theorem box27686_11_gram1123_run : box27686_11_gram1121_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271) = box27686_11_gram1123_run0 :=
  box27686_11_gram1123_run0_eq

def box27686_11_gram1123 : Tree 12 := .close 9 0x312021a7a2712130321032a721a7a371a271
private theorem box27686_11_gram1123_checked : box27686_11_gram1123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1121_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1123_run (by decide +kernel)

def box27686_11_gram1121 : Tree 12 := .split 7 0x3270213043a732a7a273a3717031 1 7 (-31178645585804) box27686_11_gram1122 box27686_11_gram1123
private theorem box27686_11_gram1121_checked : box27686_11_gram1121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1113_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1121_run box27686_11_gram1121_left_eq box27686_11_gram1121_right_eq box27686_11_gram1122_checked box27686_11_gram1123_checked

def box27686_11_gram1113 : Tree 12 := .split 2 0x54a1a471 3 7 (97934230229851) box27686_11_gram1114 box27686_11_gram1121
private theorem box27686_11_gram1113_checked : box27686_11_gram1113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1112_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1113_run box27686_11_gram1113_left_eq box27686_11_gram1113_right_eq box27686_11_gram1114_checked box27686_11_gram1121_checked

private def box27686_11_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1112_right.bind (run row27686Orientation.signs 32 0x321032a7a3212130321032a721a7a273a372a3212130321021a7a273a372321021a7a273a3722130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_11_gram1124_run0 : Option (Grid 12) := box27686_11_gram1124_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1124_run0_eq : (box27686_11_gram1112_right.bind (run row27686Orientation.signs 32 0x321032a7a3212130321032a721a7a273a372a3212130321021a7a273a372321021a7a273a3722130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a271213032a7a273a371)) = box27686_11_gram1124_run0 := by decide +kernel

private def box27686_11_gram1124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1124_run0.bind (run row27686Orientation.signs 7 0x321032a7a3212130321032a721a7))).map Grid.toRows)
private def box27686_11_gram1124_run32 : Option (Grid 12) := box27686_11_gram1124_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1124_run32_eq : (box27686_11_gram1124_run0.bind (run row27686Orientation.signs 7 0x321032a7a3212130321032a721a7)) = box27686_11_gram1124_run32 := by decide +kernel

private theorem box27686_11_gram1124_run : box27686_11_gram1112_right.bind (run row27686Orientation.signs 39 0x321032a7a3212130321032a721a7a273a372a3212130321021a7a273a372321021a7a273a3722130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a271213032a7a273a371) = box27686_11_gram1124_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x321032a7a3212130321032a721a7a273a372a3212130321021a7a273a372321021a7a273a3722130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a271213032a7a273a371 box27686_11_gram1124_run0_eq (box27686_11_gram1124_run32_eq)

def box27686_11_gram1124 : Tree 12 := .close 39 0x321032a7a3212130321032a721a7a273a372a3212130321021a7a273a372321021a7a273a3722130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a271213032a7a273a371
private theorem box27686_11_gram1124_checked : box27686_11_gram1124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1112_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1124_run (by decide +kernel)

def box27686_11_gram1112 : Tree 12 := .split 2 0x32707031 1 10 (136074157382387) box27686_11_gram1113 box27686_11_gram1124
theorem box27686_11_gram1112_checked : box27686_11_gram1112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1082_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1112_run box27686_11_gram1112_left_eq box27686_11_gram1112_right_eq box27686_11_gram1113_checked box27686_11_gram1124_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
