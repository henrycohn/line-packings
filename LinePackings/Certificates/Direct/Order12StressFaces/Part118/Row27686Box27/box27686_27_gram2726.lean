module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram2726_run : box27686_27_gram2664_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2664_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2664_right

private def box27686_27_gram2726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2664_right 0 0 1 7 (-76480314740443) false).map Grid.toRows)
private def box27686_27_gram2726_left : Option (Grid 12) := box27686_27_gram2726_leftRows.map Grid.ofRows
private theorem box27686_27_gram2726_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2664_right 0 0 1 7 (-76480314740443) false = box27686_27_gram2726_left := by decide +kernel

private def box27686_27_gram2726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2664_right 0 0 1 7 (-76480314740443) true).map Grid.toRows)
private def box27686_27_gram2726_right : Option (Grid 12) := box27686_27_gram2726_rightRows.map Grid.ofRows
private theorem box27686_27_gram2726_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2664_right 0 0 1 7 (-76480314740443) true = box27686_27_gram2726_right := by decide +kernel

private def box27686_27_gram2727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2726_left.bind (run row27686Orientation.signs 3 0x71a571327531))).map Grid.toRows)
private def box27686_27_gram2727_run0 : Option (Grid 12) := box27686_27_gram2727_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2727_run0_eq : (box27686_27_gram2726_left.bind (run row27686Orientation.signs 3 0x71a571327531)) = box27686_27_gram2727_run0 := by decide +kernel

private theorem box27686_27_gram2727_run : box27686_27_gram2726_left.bind (run row27686Orientation.signs 3 0x71a571327531) = box27686_27_gram2727_run0 :=
  box27686_27_gram2727_run0_eq

def box27686_27_gram2727 : Tree 12 := .close 3 0x71a571327531
private theorem box27686_27_gram2727_checked : box27686_27_gram2727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2726_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2727_run (by decide +kernel)

private theorem box27686_27_gram2728_run : box27686_27_gram2726_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2726_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2726_right

private def box27686_27_gram2728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2726_right 0 0 3 7 (161852697455138) false).map Grid.toRows)
private def box27686_27_gram2728_left : Option (Grid 12) := box27686_27_gram2728_leftRows.map Grid.ofRows
private theorem box27686_27_gram2728_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2726_right 0 0 3 7 (161852697455138) false = box27686_27_gram2728_left := by decide +kernel

private def box27686_27_gram2728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2726_right 0 0 3 7 (161852697455138) true).map Grid.toRows)
private def box27686_27_gram2728_right : Option (Grid 12) := box27686_27_gram2728_rightRows.map Grid.ofRows
private theorem box27686_27_gram2728_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2726_right 0 0 3 7 (161852697455138) true = box27686_27_gram2728_right := by decide +kernel

private theorem box27686_27_gram2729_run : box27686_27_gram2728_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2728_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2728_left

private def box27686_27_gram2729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2728_left 0 0 1 10 (163777510561230) false).map Grid.toRows)
private def box27686_27_gram2729_left : Option (Grid 12) := box27686_27_gram2729_leftRows.map Grid.ofRows
private theorem box27686_27_gram2729_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2728_left 0 0 1 10 (163777510561230) false = box27686_27_gram2729_left := by decide +kernel

private def box27686_27_gram2729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2728_left 0 0 1 10 (163777510561230) true).map Grid.toRows)
private def box27686_27_gram2729_right : Option (Grid 12) := box27686_27_gram2729_rightRows.map Grid.ofRows
private theorem box27686_27_gram2729_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2728_left 0 0 1 10 (163777510561230) true = box27686_27_gram2729_right := by decide +kernel

private theorem box27686_27_gram2730_run : box27686_27_gram2729_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2729_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2729_left

private def box27686_27_gram2730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2729_left 0 0 1 7 (-52355199739324) false).map Grid.toRows)
private def box27686_27_gram2730_left : Option (Grid 12) := box27686_27_gram2730_leftRows.map Grid.ofRows
private theorem box27686_27_gram2730_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2729_left 0 0 1 7 (-52355199739324) false = box27686_27_gram2730_left := by decide +kernel

private def box27686_27_gram2730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2729_left 0 0 1 7 (-52355199739324) true).map Grid.toRows)
private def box27686_27_gram2730_right : Option (Grid 12) := box27686_27_gram2730_rightRows.map Grid.ofRows
private theorem box27686_27_gram2730_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2729_left 0 0 1 7 (-52355199739324) true = box27686_27_gram2730_right := by decide +kernel

private def box27686_27_gram2731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2730_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531))).map Grid.toRows)
private def box27686_27_gram2731_run0 : Option (Grid 12) := box27686_27_gram2731_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2731_run0_eq : (box27686_27_gram2730_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531)) = box27686_27_gram2731_run0 := by decide +kernel

private theorem box27686_27_gram2731_run : box27686_27_gram2730_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531) = box27686_27_gram2731_run0 :=
  box27686_27_gram2731_run0_eq

def box27686_27_gram2731 : Tree 12 := .close 5 0xa751753171a575a17531
private theorem box27686_27_gram2731_checked : box27686_27_gram2731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2730_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2731_run (by decide +kernel)

private def box27686_27_gram2732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2730_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_27_gram2732_run0 : Option (Grid 12) := box27686_27_gram2732_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2732_run0_eq : (box27686_27_gram2730_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_27_gram2732_run0 := by decide +kernel

private theorem box27686_27_gram2732_run : box27686_27_gram2730_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_27_gram2732_run0 :=
  box27686_27_gram2732_run0_eq

private def box27686_27_gram2732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2732_run0 0 0 3 7 (138299053264921) false).map Grid.toRows)
private def box27686_27_gram2732_left : Option (Grid 12) := box27686_27_gram2732_leftRows.map Grid.ofRows
private theorem box27686_27_gram2732_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2732_run0 0 0 3 7 (138299053264921) false = box27686_27_gram2732_left := by decide +kernel

private def box27686_27_gram2732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2732_run0 0 0 3 7 (138299053264921) true).map Grid.toRows)
private def box27686_27_gram2732_right : Option (Grid 12) := box27686_27_gram2732_rightRows.map Grid.ofRows
private theorem box27686_27_gram2732_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2732_run0 0 0 3 7 (138299053264921) true = box27686_27_gram2732_right := by decide +kernel

private def box27686_27_gram2733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2732_left.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a371))).map Grid.toRows)
private def box27686_27_gram2733_run0 : Option (Grid 12) := box27686_27_gram2733_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2733_run0_eq : (box27686_27_gram2732_left.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a371)) = box27686_27_gram2733_run0 := by decide +kernel

private theorem box27686_27_gram2733_run : box27686_27_gram2732_left.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a371) = box27686_27_gram2733_run0 :=
  box27686_27_gram2733_run0_eq

private def box27686_27_gram2733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2733_run0 0 0 1 10 (141186272924059) false).map Grid.toRows)
private def box27686_27_gram2733_left : Option (Grid 12) := box27686_27_gram2733_leftRows.map Grid.ofRows
private theorem box27686_27_gram2733_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2733_run0 0 0 1 10 (141186272924059) false = box27686_27_gram2733_left := by decide +kernel

private def box27686_27_gram2733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2733_run0 0 0 1 10 (141186272924059) true).map Grid.toRows)
private def box27686_27_gram2733_right : Option (Grid 12) := box27686_27_gram2733_rightRows.map Grid.ofRows
private theorem box27686_27_gram2733_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2733_run0 0 0 1 10 (141186272924059) true = box27686_27_gram2733_right := by decide +kernel

private theorem box27686_27_gram2734_run : box27686_27_gram2733_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2733_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2733_left

private def box27686_27_gram2734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2733_left 0 0 1 7 (-40292642238764) false).map Grid.toRows)
private def box27686_27_gram2734_left : Option (Grid 12) := box27686_27_gram2734_leftRows.map Grid.ofRows
private theorem box27686_27_gram2734_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2733_left 0 0 1 7 (-40292642238764) false = box27686_27_gram2734_left := by decide +kernel

private def box27686_27_gram2734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2733_left 0 0 1 7 (-40292642238764) true).map Grid.toRows)
private def box27686_27_gram2734_right : Option (Grid 12) := box27686_27_gram2734_rightRows.map Grid.ofRows
private theorem box27686_27_gram2734_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2733_left 0 0 1 7 (-40292642238764) true = box27686_27_gram2734_right := by decide +kernel

private def box27686_27_gram2735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2734_left.bind (run row27686Orientation.signs 5 0x54715431504375a14371))).map Grid.toRows)
private def box27686_27_gram2735_run0 : Option (Grid 12) := box27686_27_gram2735_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2735_run0_eq : (box27686_27_gram2734_left.bind (run row27686Orientation.signs 5 0x54715431504375a14371)) = box27686_27_gram2735_run0 := by decide +kernel

private theorem box27686_27_gram2735_run : box27686_27_gram2734_left.bind (run row27686Orientation.signs 5 0x54715431504375a14371) = box27686_27_gram2735_run0 :=
  box27686_27_gram2735_run0_eq

private def box27686_27_gram2735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2735_run0 0 0 3 7 (126522231169812) false).map Grid.toRows)
private def box27686_27_gram2735_left : Option (Grid 12) := box27686_27_gram2735_leftRows.map Grid.ofRows
private theorem box27686_27_gram2735_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2735_run0 0 0 3 7 (126522231169812) false = box27686_27_gram2735_left := by decide +kernel

private def box27686_27_gram2735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2735_run0 0 0 3 7 (126522231169812) true).map Grid.toRows)
private def box27686_27_gram2735_right : Option (Grid 12) := box27686_27_gram2735_rightRows.map Grid.ofRows
private theorem box27686_27_gram2735_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2735_run0 0 0 3 7 (126522231169812) true = box27686_27_gram2735_right := by decide +kernel

private def box27686_27_gram2736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2735_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762182a061a5a67176212130321061a5a67176212130321061a5a67176212130321061a5a6212130321061a5a621213032106152a2715271523121303210405197315031213032a78273a073807391439043a371537143717031))).map Grid.toRows)
private def box27686_27_gram2736_run0 : Option (Grid 12) := box27686_27_gram2736_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2736_run0_eq : (box27686_27_gram2735_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762182a061a5a67176212130321061a5a67176212130321061a5a67176212130321061a5a6212130321061a5a621213032106152a2715271523121303210405197315031213032a78273a073807391439043a371537143717031)) = box27686_27_gram2736_run0 := by decide +kernel

private def box27686_27_gram2736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2736_run0.bind (run row27686Orientation.signs 18 0x61a5a671762161a5a671762182a061a5a67176212130321061a5a67176212130321061a5))).map Grid.toRows)
private def box27686_27_gram2736_run32 : Option (Grid 12) := box27686_27_gram2736_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2736_run32_eq : (box27686_27_gram2736_run0.bind (run row27686Orientation.signs 18 0x61a5a671762161a5a671762182a061a5a67176212130321061a5a67176212130321061a5)) = box27686_27_gram2736_run32 := by decide +kernel

private theorem box27686_27_gram2736_run : box27686_27_gram2735_left.bind (run row27686Orientation.signs 50 0x61a5a671762161a5a671762182a061a5a67176212130321061a5a67176212130321061a5a67176212130321061a5a6212130321061a5a621213032106152a2715271523121303210405197315031213032a78273a073807391439043a371537143717031) = box27686_27_gram2736_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x61a5a671762161a5a671762182a061a5a67176212130321061a5a67176212130321061a5a67176212130321061a5a6212130321061a5a621213032106152a2715271523121303210405197315031213032a78273a073807391439043a371537143717031 box27686_27_gram2736_run0_eq (box27686_27_gram2736_run32_eq)

private def box27686_27_gram2736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2736_run32 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram2736_left : Option (Grid 12) := box27686_27_gram2736_leftRows.map Grid.ofRows
private theorem box27686_27_gram2736_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2736_run32 0 0 1 10 (129890654105473) false = box27686_27_gram2736_left := by decide +kernel

private def box27686_27_gram2736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2736_run32 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram2736_right : Option (Grid 12) := box27686_27_gram2736_rightRows.map Grid.ofRows
private theorem box27686_27_gram2736_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2736_run32 0 0 1 10 (129890654105473) true = box27686_27_gram2736_right := by decide +kernel

private def box27686_27_gram2737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2736_left.bind (run row27686Orientation.signs 32 0x8062608182618031602182a086b996b898b661a58193807387a281a2a671967182618621762198a082a0a94086b996b898b661a5807397539143904387a2a6719671537182614351405195418621762198a082a0a94061a5a073a37275a154a1a671a471a2718261a05186217621))).map Grid.toRows)
private def box27686_27_gram2737_run0 : Option (Grid 12) := box27686_27_gram2737_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2737_run0_eq : (box27686_27_gram2736_left.bind (run row27686Orientation.signs 32 0x8062608182618031602182a086b996b898b661a58193807387a281a2a671967182618621762198a082a0a94086b996b898b661a5807397539143904387a2a6719671537182614351405195418621762198a082a0a94061a5a073a37275a154a1a671a471a2718261a05186217621)) = box27686_27_gram2737_run0 := by decide +kernel

private def box27686_27_gram2737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2737_run0.bind (run row27686Orientation.signs 23 0x8062608182618031602182a086b996b898b661a58193807387a281a2a671967182618621762198a082a0a94086b9))).map Grid.toRows)
private def box27686_27_gram2737_run32 : Option (Grid 12) := box27686_27_gram2737_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2737_run32_eq : (box27686_27_gram2737_run0.bind (run row27686Orientation.signs 23 0x8062608182618031602182a086b996b898b661a58193807387a281a2a671967182618621762198a082a0a94086b9)) = box27686_27_gram2737_run32 := by decide +kernel

private theorem box27686_27_gram2737_run : box27686_27_gram2736_left.bind (run row27686Orientation.signs 55 0x8062608182618031602182a086b996b898b661a58193807387a281a2a671967182618621762198a082a0a94086b996b898b661a5807397539143904387a2a6719671537182614351405195418621762198a082a0a94061a5a073a37275a154a1a671a471a2718261a05186217621) = box27686_27_gram2737_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x8062608182618031602182a086b996b898b661a58193807387a281a2a671967182618621762198a082a0a94086b996b898b661a5807397539143904387a2a6719671537182614351405195418621762198a082a0a94061a5a073a37275a154a1a671a471a2718261a05186217621 box27686_27_gram2737_run0_eq (box27686_27_gram2737_run32_eq)

def box27686_27_gram2737 : Tree 12 := .close 55 0x8062608182618031602182a086b996b898b661a58193807387a281a2a671967182618621762198a082a0a94086b996b898b661a5807397539143904387a2a6719671537182614351405195418621762198a082a0a94061a5a073a37275a154a1a671a471a2718261a05186217621
private theorem box27686_27_gram2737_checked : box27686_27_gram2737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2736_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2737_run (by decide +kernel)

private def box27686_27_gram2738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2736_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_27_gram2738_run0 : Option (Grid 12) := box27686_27_gram2738_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2738_run0_eq : (box27686_27_gram2736_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_27_gram2738_run0 := by decide +kernel

private theorem box27686_27_gram2738_run : box27686_27_gram2736_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_27_gram2738_run0 :=
  box27686_27_gram2738_run0_eq

def box27686_27_gram2738 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_27_gram2738_checked : box27686_27_gram2738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2736_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2738_run (by decide +kernel)

def box27686_27_gram2736 : Tree 12 := .split 50 0x61a5a671762161a5a671762182a061a5a67176212130321061a5a67176212130321061a5a67176212130321061a5a6212130321061a5a621213032106152a2715271523121303210405197315031213032a78273a073807391439043a371537143717031 1 10 (129890654105473) box27686_27_gram2737 box27686_27_gram2738
private theorem box27686_27_gram2736_checked : box27686_27_gram2736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2735_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2736_run box27686_27_gram2736_left_eq box27686_27_gram2736_right_eq box27686_27_gram2737_checked box27686_27_gram2738_checked

private def box27686_27_gram2739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2735_right.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_27_gram2739_run0 : Option (Grid 12) := box27686_27_gram2739_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2739_run0_eq : (box27686_27_gram2735_right.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_27_gram2739_run0 := by decide +kernel

private theorem box27686_27_gram2739_run : box27686_27_gram2735_right.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_27_gram2739_run0 :=
  box27686_27_gram2739_run0_eq

def box27686_27_gram2739 : Tree 12 := .close 2 0x71a57531
private theorem box27686_27_gram2739_checked : box27686_27_gram2739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2735_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2739_run (by decide +kernel)

def box27686_27_gram2735 : Tree 12 := .split 5 0x54715431504375a14371 3 7 (126522231169812) box27686_27_gram2736 box27686_27_gram2739
private theorem box27686_27_gram2735_checked : box27686_27_gram2735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2734_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2735_run box27686_27_gram2735_left_eq box27686_27_gram2735_right_eq box27686_27_gram2736_checked box27686_27_gram2739_checked

private def box27686_27_gram2740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2734_right.bind (run row27686Orientation.signs 11 0x10a3a372321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_27_gram2740_run0 : Option (Grid 12) := box27686_27_gram2740_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2740_run0_eq : (box27686_27_gram2734_right.bind (run row27686Orientation.signs 11 0x10a3a372321021a7a2712130321032a721a7a371a271)) = box27686_27_gram2740_run0 := by decide +kernel

private theorem box27686_27_gram2740_run : box27686_27_gram2734_right.bind (run row27686Orientation.signs 11 0x10a3a372321021a7a2712130321032a721a7a371a271) = box27686_27_gram2740_run0 :=
  box27686_27_gram2740_run0_eq

def box27686_27_gram2740 : Tree 12 := .close 11 0x10a3a372321021a7a2712130321032a721a7a371a271
private theorem box27686_27_gram2740_checked : box27686_27_gram2740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2734_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2740_run (by decide +kernel)

def box27686_27_gram2734 : Tree 12 := .split 0 0x0 1 7 (-40292642238764) box27686_27_gram2735 box27686_27_gram2740
private theorem box27686_27_gram2734_checked : box27686_27_gram2734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2733_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2734_run box27686_27_gram2734_left_eq box27686_27_gram2734_right_eq box27686_27_gram2735_checked box27686_27_gram2740_checked

private def box27686_27_gram2741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2733_right.bind (run row27686Orientation.signs 26 0xa072a032a251a2415231a3212130321042a721a7a073a27142302130321032a7a35170515341213032a7504375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram2741_run0 : Option (Grid 12) := box27686_27_gram2741_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2741_run0_eq : (box27686_27_gram2733_right.bind (run row27686Orientation.signs 26 0xa072a032a251a2415231a3212130321042a721a7a073a27142302130321032a7a35170515341213032a7504375a154a1a471a371)) = box27686_27_gram2741_run0 := by decide +kernel

private theorem box27686_27_gram2741_run : box27686_27_gram2733_right.bind (run row27686Orientation.signs 26 0xa072a032a251a2415231a3212130321042a721a7a073a27142302130321032a7a35170515341213032a7504375a154a1a471a371) = box27686_27_gram2741_run0 :=
  box27686_27_gram2741_run0_eq

def box27686_27_gram2741 : Tree 12 := .close 26 0xa072a032a251a2415231a3212130321042a721a7a073a27142302130321032a7a35170515341213032a7504375a154a1a471a371
private theorem box27686_27_gram2741_checked : box27686_27_gram2741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2733_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2741_run (by decide +kernel)

def box27686_27_gram2733 : Tree 12 := .split 6 0x21303210213032a7a273a371 1 10 (141186272924059) box27686_27_gram2734 box27686_27_gram2741
private theorem box27686_27_gram2733_checked : box27686_27_gram2733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2732_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2733_run box27686_27_gram2733_left_eq box27686_27_gram2733_right_eq box27686_27_gram2734_checked box27686_27_gram2741_checked

private def box27686_27_gram2742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2732_right.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531))).map Grid.toRows)
private def box27686_27_gram2742_run0 : Option (Grid 12) := box27686_27_gram2742_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2742_run0_eq : (box27686_27_gram2732_right.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531)) = box27686_27_gram2742_run0 := by decide +kernel

private theorem box27686_27_gram2742_run : box27686_27_gram2732_right.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531) = box27686_27_gram2742_run0 :=
  box27686_27_gram2742_run0_eq

def box27686_27_gram2742 : Tree 12 := .close 5 0xa17575a1753171a57531
private theorem box27686_27_gram2742_checked : box27686_27_gram2742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2732_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2742_run (by decide +kernel)

def box27686_27_gram2732 : Tree 12 := .split 1 0x4371 3 7 (138299053264921) box27686_27_gram2733 box27686_27_gram2742
private theorem box27686_27_gram2732_checked : box27686_27_gram2732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2730_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2732_run box27686_27_gram2732_left_eq box27686_27_gram2732_right_eq box27686_27_gram2733_checked box27686_27_gram2742_checked

def box27686_27_gram2730 : Tree 12 := .split 0 0x0 1 7 (-52355199739324) box27686_27_gram2731 box27686_27_gram2732
private theorem box27686_27_gram2730_checked : box27686_27_gram2730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2729_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2730_run box27686_27_gram2730_left_eq box27686_27_gram2730_right_eq box27686_27_gram2731_checked box27686_27_gram2732_checked

private def box27686_27_gram2743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2729_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_27_gram2743_run0 : Option (Grid 12) := box27686_27_gram2743_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2743_run0_eq : (box27686_27_gram2729_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_27_gram2743_run0 := by decide +kernel

private theorem box27686_27_gram2743_run : box27686_27_gram2729_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_27_gram2743_run0 :=
  box27686_27_gram2743_run0_eq

def box27686_27_gram2743 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_27_gram2743_checked : box27686_27_gram2743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2729_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2743_run (by decide +kernel)

def box27686_27_gram2729 : Tree 12 := .split 0 0x0 1 10 (163777510561230) box27686_27_gram2730 box27686_27_gram2743
private theorem box27686_27_gram2729_checked : box27686_27_gram2729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2728_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2729_run box27686_27_gram2729_left_eq box27686_27_gram2729_right_eq box27686_27_gram2730_checked box27686_27_gram2743_checked

private def box27686_27_gram2744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2728_right.bind (run row27686Orientation.signs 1 0x9731))).map Grid.toRows)
private def box27686_27_gram2744_run0 : Option (Grid 12) := box27686_27_gram2744_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2744_run0_eq : (box27686_27_gram2728_right.bind (run row27686Orientation.signs 1 0x9731)) = box27686_27_gram2744_run0 := by decide +kernel

private theorem box27686_27_gram2744_run : box27686_27_gram2728_right.bind (run row27686Orientation.signs 1 0x9731) = box27686_27_gram2744_run0 :=
  box27686_27_gram2744_run0_eq

def box27686_27_gram2744 : Tree 12 := .close 1 0x9731
private theorem box27686_27_gram2744_checked : box27686_27_gram2744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2728_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2744_run (by decide +kernel)

def box27686_27_gram2728 : Tree 12 := .split 0 0x0 3 7 (161852697455138) box27686_27_gram2729 box27686_27_gram2744
private theorem box27686_27_gram2728_checked : box27686_27_gram2728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2726_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2728_run box27686_27_gram2728_left_eq box27686_27_gram2728_right_eq box27686_27_gram2729_checked box27686_27_gram2744_checked

def box27686_27_gram2726 : Tree 12 := .split 0 0x0 1 7 (-76480314740443) box27686_27_gram2727 box27686_27_gram2728
theorem box27686_27_gram2726_checked : box27686_27_gram2726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2664_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2726_run box27686_27_gram2726_left_eq box27686_27_gram2726_right_eq box27686_27_gram2727_checked box27686_27_gram2728_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
