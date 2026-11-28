module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1280_right.bind (run row27686Orientation.signs 3 0x547143717031))).map Grid.toRows)
private def box27686_15_gram1314_run0 : Option (Grid 12) := box27686_15_gram1314_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1314_run0_eq : (box27686_15_gram1280_right.bind (run row27686Orientation.signs 3 0x547143717031)) = box27686_15_gram1314_run0 := by decide +kernel

private theorem box27686_15_gram1314_run : box27686_15_gram1280_right.bind (run row27686Orientation.signs 3 0x547143717031) = box27686_15_gram1314_run0 :=
  box27686_15_gram1314_run0_eq

private def box27686_15_gram1314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1314_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
private def box27686_15_gram1314_left : Option (Grid 12) := box27686_15_gram1314_leftRows.map Grid.ofRows
private theorem box27686_15_gram1314_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1314_run0 0 0 1 10 (137347822306155) false = box27686_15_gram1314_left := by decide +kernel

private def box27686_15_gram1314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1314_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
private def box27686_15_gram1314_right : Option (Grid 12) := box27686_15_gram1314_rightRows.map Grid.ofRows
private theorem box27686_15_gram1314_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1314_run0 0 0 1 10 (137347822306155) true = box27686_15_gram1314_right := by decide +kernel

private def box27686_15_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1314_left.bind (run row27686Orientation.signs 2 0x54a1a471))).map Grid.toRows)
private def box27686_15_gram1315_run0 : Option (Grid 12) := box27686_15_gram1315_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1315_run0_eq : (box27686_15_gram1314_left.bind (run row27686Orientation.signs 2 0x54a1a471)) = box27686_15_gram1315_run0 := by decide +kernel

private theorem box27686_15_gram1315_run : box27686_15_gram1314_left.bind (run row27686Orientation.signs 2 0x54a1a471) = box27686_15_gram1315_run0 :=
  box27686_15_gram1315_run0_eq

private def box27686_15_gram1315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1315_run0 0 0 3 7 (99178382928233) false).map Grid.toRows)
private def box27686_15_gram1315_left : Option (Grid 12) := box27686_15_gram1315_leftRows.map Grid.ofRows
private theorem box27686_15_gram1315_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1315_run0 0 0 3 7 (99178382928233) false = box27686_15_gram1315_left := by decide +kernel

private def box27686_15_gram1315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1315_run0 0 0 3 7 (99178382928233) true).map Grid.toRows)
private def box27686_15_gram1315_right : Option (Grid 12) := box27686_15_gram1315_rightRows.map Grid.ofRows
private theorem box27686_15_gram1315_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1315_run0 0 0 3 7 (99178382928233) true = box27686_15_gram1315_right := by decide +kernel

private def box27686_15_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1315_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_15_gram1316_run0 : Option (Grid 12) := box27686_15_gram1316_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1316_run0_eq : (box27686_15_gram1315_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_15_gram1316_run0 := by decide +kernel

private theorem box27686_15_gram1316_run : box27686_15_gram1315_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_15_gram1316_run0 :=
  box27686_15_gram1316_run0_eq

private def box27686_15_gram1316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1316_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram1316_left : Option (Grid 12) := box27686_15_gram1316_leftRows.map Grid.ofRows
private theorem box27686_15_gram1316_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1316_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram1316_left := by decide +kernel

private def box27686_15_gram1316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1316_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram1316_right : Option (Grid 12) := box27686_15_gram1316_rightRows.map Grid.ofRows
private theorem box27686_15_gram1316_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1316_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram1316_right := by decide +kernel

private def box27686_15_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1316_left.bind (run row27686Orientation.signs 5 0x327032a75043a3717031))).map Grid.toRows)
private def box27686_15_gram1317_run0 : Option (Grid 12) := box27686_15_gram1317_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1317_run0_eq : (box27686_15_gram1316_left.bind (run row27686Orientation.signs 5 0x327032a75043a3717031)) = box27686_15_gram1317_run0 := by decide +kernel

private theorem box27686_15_gram1317_run : box27686_15_gram1316_left.bind (run row27686Orientation.signs 5 0x327032a75043a3717031) = box27686_15_gram1317_run0 :=
  box27686_15_gram1317_run0_eq

private def box27686_15_gram1317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1317_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram1317_left : Option (Grid 12) := box27686_15_gram1317_leftRows.map Grid.ofRows
private theorem box27686_15_gram1317_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1317_run0 0 0 1 10 (125781897624851) false = box27686_15_gram1317_left := by decide +kernel

private def box27686_15_gram1317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1317_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram1317_right : Option (Grid 12) := box27686_15_gram1317_rightRows.map Grid.ofRows
private theorem box27686_15_gram1317_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1317_run0 0 0 1 10 (125781897624851) true = box27686_15_gram1317_right := by decide +kernel

private def box27686_15_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1317_left.bind (run row27686Orientation.signs 15 0x98407051503184a0a073807354715371403184a743a787a375a1a471a371))).map Grid.toRows)
private def box27686_15_gram1318_run0 : Option (Grid 12) := box27686_15_gram1318_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1318_run0_eq : (box27686_15_gram1317_left.bind (run row27686Orientation.signs 15 0x98407051503184a0a073807354715371403184a743a787a375a1a471a371)) = box27686_15_gram1318_run0 := by decide +kernel

private theorem box27686_15_gram1318_run : box27686_15_gram1317_left.bind (run row27686Orientation.signs 15 0x98407051503184a0a073807354715371403184a743a787a375a1a471a371) = box27686_15_gram1318_run0 :=
  box27686_15_gram1318_run0_eq

private def box27686_15_gram1318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1318_run0 0 0 3 7 (93202550291247) false).map Grid.toRows)
private def box27686_15_gram1318_left : Option (Grid 12) := box27686_15_gram1318_leftRows.map Grid.ofRows
private theorem box27686_15_gram1318_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1318_run0 0 0 3 7 (93202550291247) false = box27686_15_gram1318_left := by decide +kernel

private def box27686_15_gram1318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1318_run0 0 0 3 7 (93202550291247) true).map Grid.toRows)
private def box27686_15_gram1318_right : Option (Grid 12) := box27686_15_gram1318_rightRows.map Grid.ofRows
private theorem box27686_15_gram1318_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1318_run0 0 0 3 7 (93202550291247) true = box27686_15_gram1318_right := by decide +kernel

private def box27686_15_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1318_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838573975387a195418541862176219840213021a761a584938193a27382738073a653765391436352403184a03270632043a732a787a35273a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_15_gram1319_run0 : Option (Grid 12) := box27686_15_gram1319_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1319_run0_eq : (box27686_15_gram1318_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838573975387a195418541862176219840213021a761a584938193a27382738073a653765391436352403184a03270632043a732a787a35273a0726072a3715371437170313270)) = box27686_15_gram1319_run0 := by decide +kernel

private def box27686_15_gram1319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1319_run0.bind (run row27686Orientation.signs 9 0x86b996b898b69675867597838573975387a1))).map Grid.toRows)
private def box27686_15_gram1319_run32 : Option (Grid 12) := box27686_15_gram1319_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1319_run32_eq : (box27686_15_gram1319_run0.bind (run row27686Orientation.signs 9 0x86b996b898b69675867597838573975387a1)) = box27686_15_gram1319_run32 := by decide +kernel

private theorem box27686_15_gram1319_run : box27686_15_gram1318_left.bind (run row27686Orientation.signs 41 0x86b996b898b69675867597838573975387a195418541862176219840213021a761a584938193a27382738073a653765391436352403184a03270632043a732a787a35273a0726072a3715371437170313270) = box27686_15_gram1319_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86b996b898b69675867597838573975387a195418541862176219840213021a761a584938193a27382738073a653765391436352403184a03270632043a732a787a35273a0726072a3715371437170313270 box27686_15_gram1319_run0_eq (box27686_15_gram1319_run32_eq)

def box27686_15_gram1319 : Tree 12 := .close 41 0x86b996b898b69675867597838573975387a195418541862176219840213021a761a584938193a27382738073a653765391436352403184a03270632043a732a787a35273a0726072a3715371437170313270
private theorem box27686_15_gram1319_checked : box27686_15_gram1319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1318_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1319_run (by decide +kernel)

private def box27686_15_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1318_right.bind (run row27686Orientation.signs 32 0x409898b6967597838671957176219840213096b821a761a59783a273a621862184a082a032a09840213021a784938193a273827380739143615252a19541403184a03270213043a732a721a787a3a2735273a07380739143a072a3715371437170313270))).map Grid.toRows)
private def box27686_15_gram1320_run0 : Option (Grid 12) := box27686_15_gram1320_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1320_run0_eq : (box27686_15_gram1318_right.bind (run row27686Orientation.signs 32 0x409898b6967597838671957176219840213096b821a761a59783a273a621862184a082a032a09840213021a784938193a273827380739143615252a19541403184a03270213043a732a721a787a3a2735273a07380739143a072a3715371437170313270)) = box27686_15_gram1320_run0 := by decide +kernel

private def box27686_15_gram1320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1320_run0.bind (run row27686Orientation.signs 18 0x409898b6967597838671957176219840213096b821a761a59783a273a621862184a082a0))).map Grid.toRows)
private def box27686_15_gram1320_run32 : Option (Grid 12) := box27686_15_gram1320_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1320_run32_eq : (box27686_15_gram1320_run0.bind (run row27686Orientation.signs 18 0x409898b6967597838671957176219840213096b821a761a59783a273a621862184a082a0)) = box27686_15_gram1320_run32 := by decide +kernel

private theorem box27686_15_gram1320_run : box27686_15_gram1318_right.bind (run row27686Orientation.signs 50 0x409898b6967597838671957176219840213096b821a761a59783a273a621862184a082a032a09840213021a784938193a273827380739143615252a19541403184a03270213043a732a721a787a3a2735273a07380739143a072a3715371437170313270) = box27686_15_gram1320_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x409898b6967597838671957176219840213096b821a761a59783a273a621862184a082a032a09840213021a784938193a273827380739143615252a19541403184a03270213043a732a721a787a3a2735273a07380739143a072a3715371437170313270 box27686_15_gram1320_run0_eq (box27686_15_gram1320_run32_eq)

def box27686_15_gram1320 : Tree 12 := .close 50 0x409898b6967597838671957176219840213096b821a761a59783a273a621862184a082a032a09840213021a784938193a273827380739143615252a19541403184a03270213043a732a721a787a3a2735273a07380739143a072a3715371437170313270
private theorem box27686_15_gram1320_checked : box27686_15_gram1320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1318_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1320_run (by decide +kernel)

def box27686_15_gram1318 : Tree 12 := .split 15 0x98407051503184a0a073807354715371403184a743a787a375a1a471a371 3 7 (93202550291247) box27686_15_gram1319 box27686_15_gram1320
private theorem box27686_15_gram1318_checked : box27686_15_gram1318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1317_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1318_run box27686_15_gram1318_left_eq box27686_15_gram1318_right_eq box27686_15_gram1319_checked box27686_15_gram1320_checked

private def box27686_15_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1317_right.bind (run row27686Orientation.signs 32 0x218686a5617585a382a38573a2738273a372a6217621a3212130321021a7a27376a2a37261522130321021a75371a2715271213032a721a787a3a27375a1a371))).map Grid.toRows)
private def box27686_15_gram1321_run0 : Option (Grid 12) := box27686_15_gram1321_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1321_run0_eq : (box27686_15_gram1317_right.bind (run row27686Orientation.signs 32 0x218686a5617585a382a38573a2738273a372a6217621a3212130321021a7a27376a2a37261522130321021a75371a2715271213032a721a787a3a27375a1a371)) = box27686_15_gram1321_run0 := by decide +kernel

private theorem box27686_15_gram1321_run : box27686_15_gram1317_right.bind (run row27686Orientation.signs 32 0x218686a5617585a382a38573a2738273a372a6217621a3212130321021a7a27376a2a37261522130321021a75371a2715271213032a721a787a3a27375a1a371) = box27686_15_gram1321_run0 :=
  box27686_15_gram1321_run0_eq

def box27686_15_gram1321 : Tree 12 := .close 32 0x218686a5617585a382a38573a2738273a372a6217621a3212130321021a7a27376a2a37261522130321021a75371a2715271213032a721a787a3a27375a1a371
private theorem box27686_15_gram1321_checked : box27686_15_gram1321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1317_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1321_run (by decide +kernel)

def box27686_15_gram1317 : Tree 12 := .split 5 0x327032a75043a3717031 1 10 (125781897624851) box27686_15_gram1318 box27686_15_gram1321
private theorem box27686_15_gram1317_checked : box27686_15_gram1317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1316_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1317_run box27686_15_gram1317_left_eq box27686_15_gram1317_right_eq box27686_15_gram1318_checked box27686_15_gram1321_checked

private def box27686_15_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1316_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198402130321021a7617587a3a27381738073a372762184a02130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a2735273a3722130321021a7a273a37260722130321021a7a27397537653a372a271954132a097402130321021a7a27391436372537140313270213084a743a732a7a073a07287a175a15471a37143717031))).map Grid.toRows)
private def box27686_15_gram1322_run0 : Option (Grid 12) := box27686_15_gram1322_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1322_run0_eq : (box27686_15_gram1316_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198402130321021a7617587a3a27381738073a372762184a02130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a2735273a3722130321021a7a273a37260722130321021a7a27397537653a372a271954132a097402130321021a7a27391436372537140313270213084a743a732a7a073a07287a175a15471a37143717031)) = box27686_15_gram1322_run0 := by decide +kernel

private def box27686_15_gram1322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1322_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198402130321021a7617587a3a27381738073a372762184a02130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a2735273a3722130321021a7a273a3726072))).map Grid.toRows)
private def box27686_15_gram1322_run32 : Option (Grid 12) := box27686_15_gram1322_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1322_run32_eq : (box27686_15_gram1322_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198402130321021a7617587a3a27381738073a372762184a02130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a2735273a3722130321021a7a273a3726072)) = box27686_15_gram1322_run32 := by decide +kernel

private def box27686_15_gram1322_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1322_run32.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6967563758671762198402130321021a7617587a3))).map Grid.toRows)
private def box27686_15_gram1322_run64 : Option (Grid 12) := box27686_15_gram1322_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1322_run64_eq : (box27686_15_gram1322_run32.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6967563758671762198402130321021a7617587a3)) = box27686_15_gram1322_run64 := by decide +kernel

private theorem box27686_15_gram1322_run : box27686_15_gram1316_right.bind (run row27686Orientation.signs 78 0x63b996b8b39898b6967563758671762198402130321021a7617587a3a27381738073a372762184a02130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a2735273a3722130321021a7a273a37260722130321021a7a27397537653a372a271954132a097402130321021a7a27391436372537140313270213084a743a732a7a073a07287a175a15471a37143717031) = box27686_15_gram1322_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x63b996b8b39898b6967563758671762198402130321021a7617587a3a27381738073a372762184a02130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a2735273a3722130321021a7a273a37260722130321021a7a27397537653a372a271954132a097402130321021a7a27391436372537140313270213084a743a732a7a073a07287a175a15471a37143717031 box27686_15_gram1322_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x63b996b8b39898b6967563758671762198402130321021a7617587a3a27381738073a372762184a02130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a2735273a3722130321021a7a273a3726072 box27686_15_gram1322_run32_eq (box27686_15_gram1322_run64_eq))

def box27686_15_gram1322 : Tree 12 := .close 78 0x63b996b8b39898b6967563758671762198402130321021a7617587a3a27381738073a372762184a02130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a2735273a3722130321021a7a273a37260722130321021a7a27397537653a372a271954132a097402130321021a7a27391436372537140313270213084a743a732a7a073a07287a175a15471a37143717031
private theorem box27686_15_gram1322_checked : box27686_15_gram1322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1316_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1322_run (by decide +kernel)

def box27686_15_gram1316 : Tree 12 := .split 2 0x32707031 1 7 (-33254500174424) box27686_15_gram1317 box27686_15_gram1322
private theorem box27686_15_gram1316_checked : box27686_15_gram1316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1315_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1316_run box27686_15_gram1316_left_eq box27686_15_gram1316_right_eq box27686_15_gram1317_checked box27686_15_gram1322_checked

private def box27686_15_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1315_right.bind (run row27686Orientation.signs 7 0x2130327043a732a7a273a3717031))).map Grid.toRows)
private def box27686_15_gram1323_run0 : Option (Grid 12) := box27686_15_gram1323_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1323_run0_eq : (box27686_15_gram1315_right.bind (run row27686Orientation.signs 7 0x2130327043a732a7a273a3717031)) = box27686_15_gram1323_run0 := by decide +kernel

private theorem box27686_15_gram1323_run : box27686_15_gram1315_right.bind (run row27686Orientation.signs 7 0x2130327043a732a7a273a3717031) = box27686_15_gram1323_run0 :=
  box27686_15_gram1323_run0_eq

private def box27686_15_gram1323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1323_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram1323_left : Option (Grid 12) := box27686_15_gram1323_leftRows.map Grid.ofRows
private theorem box27686_15_gram1323_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1323_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram1323_left := by decide +kernel

private def box27686_15_gram1323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1323_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram1323_right : Option (Grid 12) := box27686_15_gram1323_rightRows.map Grid.ofRows
private theorem box27686_15_gram1323_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1323_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram1323_right := by decide +kernel

private def box27686_15_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1323_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984021303210617587a3762184a02130321021a761a5a62161a5a07380737653a372a271a621213063206120321021a787a3a372a2712130321021a7a27160212130321021a7a2712130321021a7a27121a7a271974021304031327084a732a787a39143a072607275a1a471a371437197317031))).map Grid.toRows)
private def box27686_15_gram1324_run0 : Option (Grid 12) := box27686_15_gram1324_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1324_run0_eq : (box27686_15_gram1323_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984021303210617587a3762184a02130321021a761a5a62161a5a07380737653a372a271a621213063206120321021a787a3a372a2712130321021a7a27160212130321021a7a2712130321021a7a27121a7a271974021304031327084a732a787a39143a072607275a1a471a371437197317031)) = box27686_15_gram1324_run0 := by decide +kernel

private def box27686_15_gram1324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1324_run0.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984021303210617587a3762184a02130321021a761a5a62161a5a07380737653a372a271a621213063206120321021a787a3a372))).map Grid.toRows)
private def box27686_15_gram1324_run32 : Option (Grid 12) := box27686_15_gram1324_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1324_run32_eq : (box27686_15_gram1324_run0.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984021303210617587a3762184a02130321021a761a5a62161a5a07380737653a372a271a621213063206120321021a787a3a372)) = box27686_15_gram1324_run32 := by decide +kernel

private theorem box27686_15_gram1324_run : box27686_15_gram1323_left.bind (run row27686Orientation.signs 64 0x86b996b898b6967186717621984021303210617587a3762184a02130321021a761a5a62161a5a07380737653a372a271a621213063206120321021a787a3a372a2712130321021a7a27160212130321021a7a2712130321021a7a27121a7a271974021304031327084a732a787a39143a072607275a1a471a371437197317031) = box27686_15_gram1324_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x86b996b898b6967186717621984021303210617587a3762184a02130321021a761a5a62161a5a07380737653a372a271a621213063206120321021a787a3a372a2712130321021a7a27160212130321021a7a2712130321021a7a27121a7a271974021304031327084a732a787a39143a072607275a1a471a371437197317031 box27686_15_gram1324_run0_eq (box27686_15_gram1324_run32_eq)

def box27686_15_gram1324 : Tree 12 := .close 64 0x86b996b898b6967186717621984021303210617587a3762184a02130321021a761a5a62161a5a07380737653a372a271a621213063206120321021a787a3a372a2712130321021a7a27160212130321021a7a2712130321021a7a27121a7a271974021304031327084a732a787a39143a072607275a1a471a371437197317031
private theorem box27686_15_gram1324_checked : box27686_15_gram1324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1323_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1324_run (by decide +kernel)

private def box27686_15_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1323_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_15_gram1325_run0 : Option (Grid 12) := box27686_15_gram1325_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1325_run0_eq : (box27686_15_gram1323_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271)) = box27686_15_gram1325_run0 := by decide +kernel

private theorem box27686_15_gram1325_run : box27686_15_gram1323_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271) = box27686_15_gram1325_run0 :=
  box27686_15_gram1325_run0_eq

def box27686_15_gram1325 : Tree 12 := .close 9 0x312021a7a2712130321032a721a7a371a271
private theorem box27686_15_gram1325_checked : box27686_15_gram1325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1323_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1325_run (by decide +kernel)

def box27686_15_gram1323 : Tree 12 := .split 7 0x2130327043a732a7a273a3717031 1 7 (-33254500174424) box27686_15_gram1324 box27686_15_gram1325
private theorem box27686_15_gram1323_checked : box27686_15_gram1323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1315_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1323_run box27686_15_gram1323_left_eq box27686_15_gram1323_right_eq box27686_15_gram1324_checked box27686_15_gram1325_checked

def box27686_15_gram1315 : Tree 12 := .split 2 0x54a1a471 3 7 (99178382928233) box27686_15_gram1316 box27686_15_gram1323
private theorem box27686_15_gram1315_checked : box27686_15_gram1315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1314_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1315_run box27686_15_gram1315_left_eq box27686_15_gram1315_right_eq box27686_15_gram1316_checked box27686_15_gram1323_checked

private def box27686_15_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1314_right.bind (run row27686Orientation.signs 12 0x2130327070a2a051503150434351534132a7a27354a1a371))).map Grid.toRows)
private def box27686_15_gram1326_run0 : Option (Grid 12) := box27686_15_gram1326_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1326_run0_eq : (box27686_15_gram1314_right.bind (run row27686Orientation.signs 12 0x2130327070a2a051503150434351534132a7a27354a1a371)) = box27686_15_gram1326_run0 := by decide +kernel

private theorem box27686_15_gram1326_run : box27686_15_gram1314_right.bind (run row27686Orientation.signs 12 0x2130327070a2a051503150434351534132a7a27354a1a371) = box27686_15_gram1326_run0 :=
  box27686_15_gram1326_run0_eq

private def box27686_15_gram1326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1326_run0 0 0 3 7 (99178382928233) false).map Grid.toRows)
private def box27686_15_gram1326_left : Option (Grid 12) := box27686_15_gram1326_leftRows.map Grid.ofRows
private theorem box27686_15_gram1326_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1326_run0 0 0 3 7 (99178382928233) false = box27686_15_gram1326_left := by decide +kernel

private def box27686_15_gram1326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1326_run0 0 0 3 7 (99178382928233) true).map Grid.toRows)
private def box27686_15_gram1326_right : Option (Grid 12) := box27686_15_gram1326_rightRows.map Grid.ofRows
private theorem box27686_15_gram1326_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1326_run0 0 0 3 7 (99178382928233) true = box27686_15_gram1326_right := by decide +kernel

private def box27686_15_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1326_left.bind (run row27686Orientation.signs 12 0x321021a7a273a37232712130321032a721a7a273a3713271))).map Grid.toRows)
private def box27686_15_gram1327_run0 : Option (Grid 12) := box27686_15_gram1327_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1327_run0_eq : (box27686_15_gram1326_left.bind (run row27686Orientation.signs 12 0x321021a7a273a37232712130321032a721a7a273a3713271)) = box27686_15_gram1327_run0 := by decide +kernel

private theorem box27686_15_gram1327_run : box27686_15_gram1326_left.bind (run row27686Orientation.signs 12 0x321021a7a273a37232712130321032a721a7a273a3713271) = box27686_15_gram1327_run0 :=
  box27686_15_gram1327_run0_eq

def box27686_15_gram1327 : Tree 12 := .close 12 0x321021a7a273a37232712130321032a721a7a273a3713271
private theorem box27686_15_gram1327_checked : box27686_15_gram1327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1326_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1327_run (by decide +kernel)

private def box27686_15_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1326_right.bind (run row27686Orientation.signs 8 0x321021a7a273a3723271213032a7a371))).map Grid.toRows)
private def box27686_15_gram1328_run0 : Option (Grid 12) := box27686_15_gram1328_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1328_run0_eq : (box27686_15_gram1326_right.bind (run row27686Orientation.signs 8 0x321021a7a273a3723271213032a7a371)) = box27686_15_gram1328_run0 := by decide +kernel

private theorem box27686_15_gram1328_run : box27686_15_gram1326_right.bind (run row27686Orientation.signs 8 0x321021a7a273a3723271213032a7a371) = box27686_15_gram1328_run0 :=
  box27686_15_gram1328_run0_eq

def box27686_15_gram1328 : Tree 12 := .close 8 0x321021a7a273a3723271213032a7a371
private theorem box27686_15_gram1328_checked : box27686_15_gram1328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1326_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1328_run (by decide +kernel)

def box27686_15_gram1326 : Tree 12 := .split 12 0x2130327070a2a051503150434351534132a7a27354a1a371 3 7 (99178382928233) box27686_15_gram1327 box27686_15_gram1328
private theorem box27686_15_gram1326_checked : box27686_15_gram1326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1314_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1326_run box27686_15_gram1326_left_eq box27686_15_gram1326_right_eq box27686_15_gram1327_checked box27686_15_gram1328_checked

def box27686_15_gram1314 : Tree 12 := .split 3 0x547143717031 1 10 (137347822306155) box27686_15_gram1315 box27686_15_gram1326
theorem box27686_15_gram1314_checked : box27686_15_gram1314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1280_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1314_run box27686_15_gram1314_left_eq box27686_15_gram1314_right_eq box27686_15_gram1315_checked box27686_15_gram1326_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
