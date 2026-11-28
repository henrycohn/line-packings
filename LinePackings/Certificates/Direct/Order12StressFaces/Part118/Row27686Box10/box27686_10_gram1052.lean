module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1026_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_10_gram1052_run0 : Option (Grid 12) := box27686_10_gram1052_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1052_run0_eq : (box27686_10_gram1026_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_10_gram1052_run0 := by decide +kernel

private theorem box27686_10_gram1052_run : box27686_10_gram1026_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_10_gram1052_run0 :=
  box27686_10_gram1052_run0_eq

private def box27686_10_gram1052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1052_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram1052_left : Option (Grid 12) := box27686_10_gram1052_leftRows.map Grid.ofRows
private theorem box27686_10_gram1052_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1052_run0 0 0 1 10 (135756195730783) false = box27686_10_gram1052_left := by decide +kernel

private def box27686_10_gram1052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1052_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram1052_right : Option (Grid 12) := box27686_10_gram1052_rightRows.map Grid.ofRows
private theorem box27686_10_gram1052_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1052_run0 0 0 1 10 (135756195730783) true = box27686_10_gram1052_right := by decide +kernel

private def box27686_10_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1052_left.bind (run row27686Orientation.signs 3 0x87a175a1a471))).map Grid.toRows)
private def box27686_10_gram1053_run0 : Option (Grid 12) := box27686_10_gram1053_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1053_run0_eq : (box27686_10_gram1052_left.bind (run row27686Orientation.signs 3 0x87a175a1a471)) = box27686_10_gram1053_run0 := by decide +kernel

private theorem box27686_10_gram1053_run : box27686_10_gram1052_left.bind (run row27686Orientation.signs 3 0x87a175a1a471) = box27686_10_gram1053_run0 :=
  box27686_10_gram1053_run0_eq

private def box27686_10_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1053_run0 0 0 3 7 (97624688250760) false).map Grid.toRows)
private def box27686_10_gram1053_left : Option (Grid 12) := box27686_10_gram1053_leftRows.map Grid.ofRows
private theorem box27686_10_gram1053_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1053_run0 0 0 3 7 (97624688250760) false = box27686_10_gram1053_left := by decide +kernel

private def box27686_10_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1053_run0 0 0 3 7 (97624688250760) true).map Grid.toRows)
private def box27686_10_gram1053_right : Option (Grid 12) := box27686_10_gram1053_rightRows.map Grid.ofRows
private theorem box27686_10_gram1053_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1053_run0 0 0 3 7 (97624688250760) true = box27686_10_gram1053_right := by decide +kernel

private def box27686_10_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1053_left.bind (run row27686Orientation.signs 6 0x32709230213043a7a273a371))).map Grid.toRows)
private def box27686_10_gram1054_run0 : Option (Grid 12) := box27686_10_gram1054_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1054_run0_eq : (box27686_10_gram1053_left.bind (run row27686Orientation.signs 6 0x32709230213043a7a273a371)) = box27686_10_gram1054_run0 := by decide +kernel

private theorem box27686_10_gram1054_run : box27686_10_gram1053_left.bind (run row27686Orientation.signs 6 0x32709230213043a7a273a371) = box27686_10_gram1054_run0 :=
  box27686_10_gram1054_run0_eq

private def box27686_10_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1054_run0 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram1054_left : Option (Grid 12) := box27686_10_gram1054_leftRows.map Grid.ofRows
private theorem box27686_10_gram1054_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1054_run0 0 0 1 7 (-30660818386996) false = box27686_10_gram1054_left := by decide +kernel

private def box27686_10_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1054_run0 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram1054_right : Option (Grid 12) := box27686_10_gram1054_rightRows.map Grid.ofRows
private theorem box27686_10_gram1054_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1054_run0 0 0 1 7 (-30660818386996) true = box27686_10_gram1054_right := by decide +kernel

private def box27686_10_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1054_left.bind (run row27686Orientation.signs 17 0x8193984084a0217380734031327084a787a3a0739143a0726072a471a37143717031))).map Grid.toRows)
private def box27686_10_gram1055_run0 : Option (Grid 12) := box27686_10_gram1055_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1055_run0_eq : (box27686_10_gram1054_left.bind (run row27686Orientation.signs 17 0x8193984084a0217380734031327084a787a3a0739143a0726072a471a37143717031)) = box27686_10_gram1055_run0 := by decide +kernel

private theorem box27686_10_gram1055_run : box27686_10_gram1054_left.bind (run row27686Orientation.signs 17 0x8193984084a0217380734031327084a787a3a0739143a0726072a471a37143717031) = box27686_10_gram1055_run0 :=
  box27686_10_gram1055_run0_eq

private def box27686_10_gram1055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1055_run0 0 0 1 10 (124078931581473) false).map Grid.toRows)
private def box27686_10_gram1055_left : Option (Grid 12) := box27686_10_gram1055_leftRows.map Grid.ofRows
private theorem box27686_10_gram1055_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1055_run0 0 0 1 10 (124078931581473) false = box27686_10_gram1055_left := by decide +kernel

private def box27686_10_gram1055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1055_run0 0 0 1 10 (124078931581473) true).map Grid.toRows)
private def box27686_10_gram1055_right : Option (Grid 12) := box27686_10_gram1055_rightRows.map Grid.ofRows
private theorem box27686_10_gram1055_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1055_run0 0 0 1 10 (124078931581473) true = box27686_10_gram1055_right := by decide +kernel

private def box27686_10_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1055_left.bind (run row27686Orientation.signs 17 0x87a17051503184a08193a07380735073914354715371403143a787a175a1a471a371))).map Grid.toRows)
private def box27686_10_gram1056_run0 : Option (Grid 12) := box27686_10_gram1056_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1056_run0_eq : (box27686_10_gram1055_left.bind (run row27686Orientation.signs 17 0x87a17051503184a08193a07380735073914354715371403143a787a175a1a471a371)) = box27686_10_gram1056_run0 := by decide +kernel

private theorem box27686_10_gram1056_run : box27686_10_gram1055_left.bind (run row27686Orientation.signs 17 0x87a17051503184a08193a07380735073914354715371403143a787a175a1a471a371) = box27686_10_gram1056_run0 :=
  box27686_10_gram1056_run0_eq

private def box27686_10_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1056_run0 0 0 3 7 (91613849785433) false).map Grid.toRows)
private def box27686_10_gram1056_left : Option (Grid 12) := box27686_10_gram1056_leftRows.map Grid.ofRows
private theorem box27686_10_gram1056_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1056_run0 0 0 3 7 (91613849785433) false = box27686_10_gram1056_left := by decide +kernel

private def box27686_10_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1056_run0 0 0 3 7 (91613849785433) true).map Grid.toRows)
private def box27686_10_gram1056_right : Option (Grid 12) := box27686_10_gram1056_rightRows.map Grid.ofRows
private theorem box27686_10_gram1056_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1056_run0 0 0 3 7 (91613849785433) true = box27686_10_gram1056_right := by decide +kernel

private def box27686_10_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1056_left.bind (run row27686Orientation.signs 32 0x98b696759783975387a18671957195417621984096b821a786a561a58493819397838573a273217380739753a653914390437692635287a19541403184a092a032a0a9409840632043a732a7849381939783a2735273a07380739143a072a3715371437170313270))).map Grid.toRows)
private def box27686_10_gram1057_run0 : Option (Grid 12) := box27686_10_gram1057_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1057_run0_eq : (box27686_10_gram1056_left.bind (run row27686Orientation.signs 32 0x98b696759783975387a18671957195417621984096b821a786a561a58493819397838573a273217380739753a653914390437692635287a19541403184a092a032a0a9409840632043a732a7849381939783a2735273a07380739143a072a3715371437170313270)) = box27686_10_gram1057_run0 := by decide +kernel

private def box27686_10_gram1057_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1057_run0.bind (run row27686Orientation.signs 20 0x98b696759783975387a18671957195417621984096b821a786a561a58493819397838573a2732173))).map Grid.toRows)
private def box27686_10_gram1057_run32 : Option (Grid 12) := box27686_10_gram1057_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1057_run32_eq : (box27686_10_gram1057_run0.bind (run row27686Orientation.signs 20 0x98b696759783975387a18671957195417621984096b821a786a561a58493819397838573a2732173)) = box27686_10_gram1057_run32 := by decide +kernel

private theorem box27686_10_gram1057_run : box27686_10_gram1056_left.bind (run row27686Orientation.signs 52 0x98b696759783975387a18671957195417621984096b821a786a561a58493819397838573a273217380739753a653914390437692635287a19541403184a092a032a0a9409840632043a732a7849381939783a2735273a07380739143a072a3715371437170313270) = box27686_10_gram1057_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x98b696759783975387a18671957195417621984096b821a786a561a58493819397838573a273217380739753a653914390437692635287a19541403184a092a032a0a9409840632043a732a7849381939783a2735273a07380739143a072a3715371437170313270 box27686_10_gram1057_run0_eq (box27686_10_gram1057_run32_eq)

def box27686_10_gram1057 : Tree 12 := .close 52 0x98b696759783975387a18671957195417621984096b821a786a561a58493819397838573a273217380739753a653914390437692635287a19541403184a092a032a0a9409840632043a732a7849381939783a2735273a07380739143a072a3715371437170313270
private theorem box27686_10_gram1057_checked : box27686_10_gram1057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1056_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1057_run (by decide +kernel)

private def box27686_10_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1056_right.bind (run row27686Orientation.signs 32 0x98b69675867597838573975387a1957195418621762182a09840213061a5849381938073a6539143769296726352403184a092a03270a940632043a732a721a7a2735273a073a072a3715371973170313270))).map Grid.toRows)
private def box27686_10_gram1058_run0 : Option (Grid 12) := box27686_10_gram1058_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1058_run0_eq : (box27686_10_gram1056_right.bind (run row27686Orientation.signs 32 0x98b69675867597838573975387a1957195418621762182a09840213061a5849381938073a6539143769296726352403184a092a03270a940632043a732a721a7a2735273a073a072a3715371973170313270)) = box27686_10_gram1058_run0 := by decide +kernel

private def box27686_10_gram1058_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1058_run0.bind (run row27686Orientation.signs 9 0x98b69675867597838573975387a195719541))).map Grid.toRows)
private def box27686_10_gram1058_run32 : Option (Grid 12) := box27686_10_gram1058_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1058_run32_eq : (box27686_10_gram1058_run0.bind (run row27686Orientation.signs 9 0x98b69675867597838573975387a195719541)) = box27686_10_gram1058_run32 := by decide +kernel

private theorem box27686_10_gram1058_run : box27686_10_gram1056_right.bind (run row27686Orientation.signs 41 0x98b69675867597838573975387a1957195418621762182a09840213061a5849381938073a6539143769296726352403184a092a03270a940632043a732a721a7a2735273a073a072a3715371973170313270) = box27686_10_gram1058_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b69675867597838573975387a1957195418621762182a09840213061a5849381938073a6539143769296726352403184a092a03270a940632043a732a721a7a2735273a073a072a3715371973170313270 box27686_10_gram1058_run0_eq (box27686_10_gram1058_run32_eq)

def box27686_10_gram1058 : Tree 12 := .close 41 0x98b69675867597838573975387a1957195418621762182a09840213061a5849381938073a6539143769296726352403184a092a03270a940632043a732a721a7a2735273a073a072a3715371973170313270
private theorem box27686_10_gram1058_checked : box27686_10_gram1058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1056_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1058_run (by decide +kernel)

def box27686_10_gram1056 : Tree 12 := .split 17 0x87a17051503184a08193a07380735073914354715371403143a787a175a1a471a371 3 7 (91613849785433) box27686_10_gram1057 box27686_10_gram1058
private theorem box27686_10_gram1056_checked : box27686_10_gram1056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1055_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1056_run box27686_10_gram1056_left_eq box27686_10_gram1056_right_eq box27686_10_gram1057_checked box27686_10_gram1058_checked

private def box27686_10_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1055_right.bind (run row27686Orientation.signs 32 0x21868675617587a385a382a3a273a3728571a27186217621a3212130321021a761a587a3a653a37263525371a2718271527132a021306320321082a732a721a7a273a07387a175a1a371))).map Grid.toRows)
private def box27686_10_gram1059_run0 : Option (Grid 12) := box27686_10_gram1059_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1059_run0_eq : (box27686_10_gram1055_right.bind (run row27686Orientation.signs 32 0x21868675617587a385a382a3a273a3728571a27186217621a3212130321021a761a587a3a653a37263525371a2718271527132a021306320321082a732a721a7a273a07387a175a1a371)) = box27686_10_gram1059_run0 := by decide +kernel

private def box27686_10_gram1059_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1059_run0.bind (run row27686Orientation.signs 5 0x21868675617587a385a3))).map Grid.toRows)
private def box27686_10_gram1059_run32 : Option (Grid 12) := box27686_10_gram1059_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1059_run32_eq : (box27686_10_gram1059_run0.bind (run row27686Orientation.signs 5 0x21868675617587a385a3)) = box27686_10_gram1059_run32 := by decide +kernel

private theorem box27686_10_gram1059_run : box27686_10_gram1055_right.bind (run row27686Orientation.signs 37 0x21868675617587a385a382a3a273a3728571a27186217621a3212130321021a761a587a3a653a37263525371a2718271527132a021306320321082a732a721a7a273a07387a175a1a371) = box27686_10_gram1059_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x21868675617587a385a382a3a273a3728571a27186217621a3212130321021a761a587a3a653a37263525371a2718271527132a021306320321082a732a721a7a273a07387a175a1a371 box27686_10_gram1059_run0_eq (box27686_10_gram1059_run32_eq)

def box27686_10_gram1059 : Tree 12 := .close 37 0x21868675617587a385a382a3a273a3728571a27186217621a3212130321021a761a587a3a653a37263525371a2718271527132a021306320321082a732a721a7a273a07387a175a1a371
private theorem box27686_10_gram1059_checked : box27686_10_gram1059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1055_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1059_run (by decide +kernel)

def box27686_10_gram1055 : Tree 12 := .split 17 0x8193984084a0217380734031327084a787a3a0739143a0726072a471a37143717031 1 10 (124078931581473) box27686_10_gram1056 box27686_10_gram1059
private theorem box27686_10_gram1055_checked : box27686_10_gram1055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1054_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1055_run box27686_10_gram1055_left_eq box27686_10_gram1055_right_eq box27686_10_gram1056_checked box27686_10_gram1059_checked

private def box27686_10_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1054_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186716371762198402130321021a7617587a3a27381738073a372762184a02130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a27352739753a37232a097402130321021a7a273a0725371a2719541403132a02130321084a743a732a7a2732173a0739143a072607287a175a15471a371437176517031))).map Grid.toRows)
private def box27686_10_gram1060_run0 : Option (Grid 12) := box27686_10_gram1060_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1060_run0_eq : (box27686_10_gram1054_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186716371762198402130321021a7617587a3a27381738073a372762184a02130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a27352739753a37232a097402130321021a7a273a0725371a2719541403132a02130321084a743a732a7a2732173a0739143a072607287a175a15471a371437176517031)) = box27686_10_gram1060_run0 := by decide +kernel

private def box27686_10_gram1060_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1060_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186716371762198402130321021a7617587a3a27381738073a372762184a02130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a2735273))).map Grid.toRows)
private def box27686_10_gram1060_run32 : Option (Grid 12) := box27686_10_gram1060_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1060_run32_eq : (box27686_10_gram1060_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186716371762198402130321021a7617587a3a27381738073a372762184a02130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a2735273)) = box27686_10_gram1060_run32 := by decide +kernel

private def box27686_10_gram1060_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1060_run32.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967186716371))).map Grid.toRows)
private def box27686_10_gram1060_run64 : Option (Grid 12) := box27686_10_gram1060_run64Rows.map Grid.ofRows
private theorem box27686_10_gram1060_run64_eq : (box27686_10_gram1060_run32.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967186716371)) = box27686_10_gram1060_run64 := by decide +kernel

private theorem box27686_10_gram1060_run : box27686_10_gram1054_right.bind (run row27686Orientation.signs 71 0x63b996b8b39898b6967186716371762198402130321021a7617587a3a27381738073a372762184a02130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a27352739753a37232a097402130321021a7a273a0725371a2719541403132a02130321084a743a732a7a2732173a0739143a072607287a175a15471a371437176517031) = box27686_10_gram1060_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x63b996b8b39898b6967186716371762198402130321021a7617587a3a27381738073a372762184a02130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a27352739753a37232a097402130321021a7a273a0725371a2719541403132a02130321084a743a732a7a2732173a0739143a072607287a175a15471a371437176517031 box27686_10_gram1060_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b6967186716371762198402130321021a7617587a3a27381738073a372762184a02130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a2735273 box27686_10_gram1060_run32_eq (box27686_10_gram1060_run64_eq))

def box27686_10_gram1060 : Tree 12 := .close 71 0x63b996b8b39898b6967186716371762198402130321021a7617587a3a27381738073a372762184a02130321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a27352739753a37232a097402130321021a7a273a0725371a2719541403132a02130321084a743a732a7a2732173a0739143a072607287a175a15471a371437176517031
private theorem box27686_10_gram1060_checked : box27686_10_gram1060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1054_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1060_run (by decide +kernel)

def box27686_10_gram1054 : Tree 12 := .split 6 0x32709230213043a7a273a371 1 7 (-30660818386996) box27686_10_gram1055 box27686_10_gram1060
private theorem box27686_10_gram1054_checked : box27686_10_gram1054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1053_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1054_run box27686_10_gram1054_left_eq box27686_10_gram1054_right_eq box27686_10_gram1055_checked box27686_10_gram1060_checked

private def box27686_10_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1053_right.bind (run row27686Orientation.signs 7 0x2130327043a732a7a273a3717031))).map Grid.toRows)
private def box27686_10_gram1061_run0 : Option (Grid 12) := box27686_10_gram1061_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1061_run0_eq : (box27686_10_gram1053_right.bind (run row27686Orientation.signs 7 0x2130327043a732a7a273a3717031)) = box27686_10_gram1061_run0 := by decide +kernel

private theorem box27686_10_gram1061_run : box27686_10_gram1053_right.bind (run row27686Orientation.signs 7 0x2130327043a732a7a273a3717031) = box27686_10_gram1061_run0 :=
  box27686_10_gram1061_run0_eq

private def box27686_10_gram1061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1061_run0 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram1061_left : Option (Grid 12) := box27686_10_gram1061_leftRows.map Grid.ofRows
private theorem box27686_10_gram1061_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1061_run0 0 0 1 7 (-30660818386996) false = box27686_10_gram1061_left := by decide +kernel

private def box27686_10_gram1061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1061_run0 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram1061_right : Option (Grid 12) := box27686_10_gram1061_rightRows.map Grid.ofRows
private theorem box27686_10_gram1061_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1061_run0 0 0 1 7 (-30660818386996) true = box27686_10_gram1061_right := by decide +kernel

private def box27686_10_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1061_left.bind (run row27686Orientation.signs 32 0xa382a372a27182612130321086b996b821a796758675617587a385738273a3728671a27176212130321021a761a587a376a2a3729571a2718541a621984021306120321021a784939753a271954198a084a0a9409740213021a7807354715371a27140313270213084a732a721a787a3a0739143a072607275a1a471a3714371a2717031))).map Grid.toRows)
private def box27686_10_gram1062_run0 : Option (Grid 12) := box27686_10_gram1062_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1062_run0_eq : (box27686_10_gram1061_left.bind (run row27686Orientation.signs 32 0xa382a372a27182612130321086b996b821a796758675617587a385738273a3728671a27176212130321021a761a587a376a2a3729571a2718541a621984021306120321021a784939753a271954198a084a0a9409740213021a7807354715371a27140313270213084a732a721a787a3a0739143a072607275a1a471a3714371a2717031)) = box27686_10_gram1062_run0 := by decide +kernel

private def box27686_10_gram1062_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1062_run0.bind (run row27686Orientation.signs 32 0xa382a372a27182612130321086b996b821a796758675617587a385738273a3728671a27176212130321021a761a587a376a2a3729571a2718541a6219840213061203210))).map Grid.toRows)
private def box27686_10_gram1062_run32 : Option (Grid 12) := box27686_10_gram1062_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1062_run32_eq : (box27686_10_gram1062_run0.bind (run row27686Orientation.signs 32 0xa382a372a27182612130321086b996b821a796758675617587a385738273a3728671a27176212130321021a761a587a376a2a3729571a2718541a6219840213061203210)) = box27686_10_gram1062_run32 := by decide +kernel

private def box27686_10_gram1062_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1062_run32.bind (run row27686Orientation.signs 2 0xa382a372))).map Grid.toRows)
private def box27686_10_gram1062_run64 : Option (Grid 12) := box27686_10_gram1062_run64Rows.map Grid.ofRows
private theorem box27686_10_gram1062_run64_eq : (box27686_10_gram1062_run32.bind (run row27686Orientation.signs 2 0xa382a372)) = box27686_10_gram1062_run64 := by decide +kernel

private theorem box27686_10_gram1062_run : box27686_10_gram1061_left.bind (run row27686Orientation.signs 66 0xa382a372a27182612130321086b996b821a796758675617587a385738273a3728671a27176212130321021a761a587a376a2a3729571a2718541a621984021306120321021a784939753a271954198a084a0a9409740213021a7807354715371a27140313270213084a732a721a787a3a0739143a072607275a1a471a3714371a2717031) = box27686_10_gram1062_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xa382a372a27182612130321086b996b821a796758675617587a385738273a3728671a27176212130321021a761a587a376a2a3729571a2718541a621984021306120321021a784939753a271954198a084a0a9409740213021a7807354715371a27140313270213084a732a721a787a3a0739143a072607275a1a471a3714371a2717031 box27686_10_gram1062_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xa382a372a27182612130321086b996b821a796758675617587a385738273a3728671a27176212130321021a761a587a376a2a3729571a2718541a6219840213061203210 box27686_10_gram1062_run32_eq (box27686_10_gram1062_run64_eq))

def box27686_10_gram1062 : Tree 12 := .close 66 0xa382a372a27182612130321086b996b821a796758675617587a385738273a3728671a27176212130321021a761a587a376a2a3729571a2718541a621984021306120321021a784939753a271954198a084a0a9409740213021a7807354715371a27140313270213084a732a721a787a3a0739143a072607275a1a471a3714371a2717031
private theorem box27686_10_gram1062_checked : box27686_10_gram1062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1061_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1062_run (by decide +kernel)

private def box27686_10_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1061_right.bind (run row27686Orientation.signs 8 0x312021a7a271213032a721a7a371a271))).map Grid.toRows)
private def box27686_10_gram1063_run0 : Option (Grid 12) := box27686_10_gram1063_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1063_run0_eq : (box27686_10_gram1061_right.bind (run row27686Orientation.signs 8 0x312021a7a271213032a721a7a371a271)) = box27686_10_gram1063_run0 := by decide +kernel

private theorem box27686_10_gram1063_run : box27686_10_gram1061_right.bind (run row27686Orientation.signs 8 0x312021a7a271213032a721a7a371a271) = box27686_10_gram1063_run0 :=
  box27686_10_gram1063_run0_eq

def box27686_10_gram1063 : Tree 12 := .close 8 0x312021a7a271213032a721a7a371a271
private theorem box27686_10_gram1063_checked : box27686_10_gram1063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1061_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1063_run (by decide +kernel)

def box27686_10_gram1061 : Tree 12 := .split 7 0x2130327043a732a7a273a3717031 1 7 (-30660818386996) box27686_10_gram1062 box27686_10_gram1063
private theorem box27686_10_gram1061_checked : box27686_10_gram1061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1053_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1061_run box27686_10_gram1061_left_eq box27686_10_gram1061_right_eq box27686_10_gram1062_checked box27686_10_gram1063_checked

def box27686_10_gram1053 : Tree 12 := .split 3 0x87a175a1a471 3 7 (97624688250760) box27686_10_gram1054 box27686_10_gram1061
private theorem box27686_10_gram1053_checked : box27686_10_gram1053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1052_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1053_run box27686_10_gram1053_left_eq box27686_10_gram1053_right_eq box27686_10_gram1054_checked box27686_10_gram1061_checked

private def box27686_10_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1052_right.bind (run row27686Orientation.signs 32 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a3722130321021a7a2712130321021a7a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_10_gram1064_run0 : Option (Grid 12) := box27686_10_gram1064_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1064_run0_eq : (box27686_10_gram1052_right.bind (run row27686Orientation.signs 32 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a3722130321021a7a2712130321021a7a2712130321021a7a271213032a7a273a371)) = box27686_10_gram1064_run0 := by decide +kernel

private theorem box27686_10_gram1064_run : box27686_10_gram1052_right.bind (run row27686Orientation.signs 32 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a3722130321021a7a2712130321021a7a2712130321021a7a271213032a7a273a371) = box27686_10_gram1064_run0 :=
  box27686_10_gram1064_run0_eq

def box27686_10_gram1064 : Tree 12 := .close 32 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a3722130321021a7a2712130321021a7a2712130321021a7a271213032a7a273a371
private theorem box27686_10_gram1064_checked : box27686_10_gram1064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1052_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1064_run (by decide +kernel)

def box27686_10_gram1052 : Tree 12 := .split 2 0x32707031 1 10 (135756195730783) box27686_10_gram1053 box27686_10_gram1064
theorem box27686_10_gram1052_checked : box27686_10_gram1052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1026_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1052_run box27686_10_gram1052_left_eq box27686_10_gram1052_right_eq box27686_10_gram1053_checked box27686_10_gram1064_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
