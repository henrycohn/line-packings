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
private theorem box27686_15_gram1406_run : box27686_15_gram1340_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1340_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1340_right

private def box27686_15_gram1406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1340_right 0 0 1 7 (-85453196053464) false).map Grid.toRows)
private def box27686_15_gram1406_left : Option (Grid 12) := box27686_15_gram1406_leftRows.map Grid.ofRows
private theorem box27686_15_gram1406_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1340_right 0 0 1 7 (-85453196053464) false = box27686_15_gram1406_left := by decide +kernel

private def box27686_15_gram1406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1340_right 0 0 1 7 (-85453196053464) true).map Grid.toRows)
private def box27686_15_gram1406_right : Option (Grid 12) := box27686_15_gram1406_rightRows.map Grid.ofRows
private theorem box27686_15_gram1406_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1340_right 0 0 1 7 (-85453196053464) true = box27686_15_gram1406_right := by decide +kernel

private def box27686_15_gram1407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1406_left.bind (run row27686Orientation.signs 4 0x71a5713232717531))).map Grid.toRows)
private def box27686_15_gram1407_run0 : Option (Grid 12) := box27686_15_gram1407_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1407_run0_eq : (box27686_15_gram1406_left.bind (run row27686Orientation.signs 4 0x71a5713232717531)) = box27686_15_gram1407_run0 := by decide +kernel

private theorem box27686_15_gram1407_run : box27686_15_gram1406_left.bind (run row27686Orientation.signs 4 0x71a5713232717531) = box27686_15_gram1407_run0 :=
  box27686_15_gram1407_run0_eq

def box27686_15_gram1407 : Tree 12 := .close 4 0x71a5713232717531
private theorem box27686_15_gram1407_checked : box27686_15_gram1407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1406_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1407_run (by decide +kernel)

private theorem box27686_15_gram1408_run : box27686_15_gram1406_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1406_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1406_right

private def box27686_15_gram1408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1406_right 0 0 3 7 (158936709298090) false).map Grid.toRows)
private def box27686_15_gram1408_left : Option (Grid 12) := box27686_15_gram1408_leftRows.map Grid.ofRows
private theorem box27686_15_gram1408_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1406_right 0 0 3 7 (158936709298090) false = box27686_15_gram1408_left := by decide +kernel

private def box27686_15_gram1408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1406_right 0 0 3 7 (158936709298090) true).map Grid.toRows)
private def box27686_15_gram1408_right : Option (Grid 12) := box27686_15_gram1408_rightRows.map Grid.ofRows
private theorem box27686_15_gram1408_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1406_right 0 0 3 7 (158936709298090) true = box27686_15_gram1408_right := by decide +kernel

private theorem box27686_15_gram1409_run : box27686_15_gram1408_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1408_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1408_left

private def box27686_15_gram1409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1408_left 0 0 1 10 (160479671668762) false).map Grid.toRows)
private def box27686_15_gram1409_left : Option (Grid 12) := box27686_15_gram1409_leftRows.map Grid.ofRows
private theorem box27686_15_gram1409_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1408_left 0 0 1 10 (160479671668762) false = box27686_15_gram1409_left := by decide +kernel

private def box27686_15_gram1409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1408_left 0 0 1 10 (160479671668762) true).map Grid.toRows)
private def box27686_15_gram1409_right : Option (Grid 12) := box27686_15_gram1409_rightRows.map Grid.ofRows
private theorem box27686_15_gram1409_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1408_left 0 0 1 10 (160479671668762) true = box27686_15_gram1409_right := by decide +kernel

private theorem box27686_15_gram1410_run : box27686_15_gram1409_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1409_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1409_left

private def box27686_15_gram1410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1409_left 0 0 1 7 (-53570885773292) false).map Grid.toRows)
private def box27686_15_gram1410_left : Option (Grid 12) := box27686_15_gram1410_leftRows.map Grid.ofRows
private theorem box27686_15_gram1410_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1409_left 0 0 1 7 (-53570885773292) false = box27686_15_gram1410_left := by decide +kernel

private def box27686_15_gram1410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1409_left 0 0 1 7 (-53570885773292) true).map Grid.toRows)
private def box27686_15_gram1410_right : Option (Grid 12) := box27686_15_gram1410_rightRows.map Grid.ofRows
private theorem box27686_15_gram1410_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1409_left 0 0 1 7 (-53570885773292) true = box27686_15_gram1410_right := by decide +kernel

private def box27686_15_gram1411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1410_left.bind (run row27686Orientation.signs 4 0x71a5753171a57531))).map Grid.toRows)
private def box27686_15_gram1411_run0 : Option (Grid 12) := box27686_15_gram1411_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1411_run0_eq : (box27686_15_gram1410_left.bind (run row27686Orientation.signs 4 0x71a5753171a57531)) = box27686_15_gram1411_run0 := by decide +kernel

private theorem box27686_15_gram1411_run : box27686_15_gram1410_left.bind (run row27686Orientation.signs 4 0x71a5753171a57531) = box27686_15_gram1411_run0 :=
  box27686_15_gram1411_run0_eq

def box27686_15_gram1411 : Tree 12 := .close 4 0x71a5753171a57531
private theorem box27686_15_gram1411_checked : box27686_15_gram1411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1410_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1411_run (by decide +kernel)

private theorem box27686_15_gram1412_run : box27686_15_gram1410_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1410_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1410_right

private def box27686_15_gram1412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1410_right 0 0 3 7 (135033378750147) false).map Grid.toRows)
private def box27686_15_gram1412_left : Option (Grid 12) := box27686_15_gram1412_leftRows.map Grid.ofRows
private theorem box27686_15_gram1412_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1410_right 0 0 3 7 (135033378750147) false = box27686_15_gram1412_left := by decide +kernel

private def box27686_15_gram1412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1410_right 0 0 3 7 (135033378750147) true).map Grid.toRows)
private def box27686_15_gram1412_right : Option (Grid 12) := box27686_15_gram1412_rightRows.map Grid.ofRows
private theorem box27686_15_gram1412_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1410_right 0 0 3 7 (135033378750147) true = box27686_15_gram1412_right := by decide +kernel

private def box27686_15_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1412_left.bind (run row27686Orientation.signs 5 0x3210a273213032a7a371))).map Grid.toRows)
private def box27686_15_gram1413_run0 : Option (Grid 12) := box27686_15_gram1413_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1413_run0_eq : (box27686_15_gram1412_left.bind (run row27686Orientation.signs 5 0x3210a273213032a7a371)) = box27686_15_gram1413_run0 := by decide +kernel

private theorem box27686_15_gram1413_run : box27686_15_gram1412_left.bind (run row27686Orientation.signs 5 0x3210a273213032a7a371) = box27686_15_gram1413_run0 :=
  box27686_15_gram1413_run0_eq

private def box27686_15_gram1413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1413_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
private def box27686_15_gram1413_left : Option (Grid 12) := box27686_15_gram1413_leftRows.map Grid.ofRows
private theorem box27686_15_gram1413_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1413_run0 0 0 1 10 (137347822306155) false = box27686_15_gram1413_left := by decide +kernel

private def box27686_15_gram1413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1413_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
private def box27686_15_gram1413_right : Option (Grid 12) := box27686_15_gram1413_rightRows.map Grid.ofRows
private theorem box27686_15_gram1413_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1413_run0 0 0 1 10 (137347822306155) true = box27686_15_gram1413_right := by decide +kernel

private theorem box27686_15_gram1414_run : box27686_15_gram1413_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1413_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1413_left

private def box27686_15_gram1414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1413_left 0 0 1 7 (-37629730633206) false).map Grid.toRows)
private def box27686_15_gram1414_left : Option (Grid 12) := box27686_15_gram1414_leftRows.map Grid.ofRows
private theorem box27686_15_gram1414_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1413_left 0 0 1 7 (-37629730633206) false = box27686_15_gram1414_left := by decide +kernel

private def box27686_15_gram1414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1413_left 0 0 1 7 (-37629730633206) true).map Grid.toRows)
private def box27686_15_gram1414_right : Option (Grid 12) := box27686_15_gram1414_rightRows.map Grid.ofRows
private theorem box27686_15_gram1414_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1413_left 0 0 1 7 (-37629730633206) true = box27686_15_gram1414_right := by decide +kernel

private def box27686_15_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1414_left.bind (run row27686Orientation.signs 16 0x3210a271a051405150312130321054715371213032a7504375a1a471a3714371))).map Grid.toRows)
private def box27686_15_gram1415_run0 : Option (Grid 12) := box27686_15_gram1415_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1415_run0_eq : (box27686_15_gram1414_left.bind (run row27686Orientation.signs 16 0x3210a271a051405150312130321054715371213032a7504375a1a471a3714371)) = box27686_15_gram1415_run0 := by decide +kernel

private theorem box27686_15_gram1415_run : box27686_15_gram1414_left.bind (run row27686Orientation.signs 16 0x3210a271a051405150312130321054715371213032a7504375a1a471a3714371) = box27686_15_gram1415_run0 :=
  box27686_15_gram1415_run0_eq

private def box27686_15_gram1415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1415_run0 0 0 3 7 (123081713476176) false).map Grid.toRows)
private def box27686_15_gram1415_left : Option (Grid 12) := box27686_15_gram1415_leftRows.map Grid.ofRows
private theorem box27686_15_gram1415_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1415_run0 0 0 3 7 (123081713476176) false = box27686_15_gram1415_left := by decide +kernel

private def box27686_15_gram1415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1415_run0 0 0 3 7 (123081713476176) true).map Grid.toRows)
private def box27686_15_gram1415_right : Option (Grid 12) := box27686_15_gram1415_rightRows.map Grid.ofRows
private theorem box27686_15_gram1415_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1415_run0 0 0 3 7 (123081713476176) true = box27686_15_gram1415_right := by decide +kernel

private def box27686_15_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1415_left.bind (run row27686Orientation.signs 6 0x21303210213032a7a3717031))).map Grid.toRows)
private def box27686_15_gram1416_run0 : Option (Grid 12) := box27686_15_gram1416_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1416_run0_eq : (box27686_15_gram1415_left.bind (run row27686Orientation.signs 6 0x21303210213032a7a3717031)) = box27686_15_gram1416_run0 := by decide +kernel

private theorem box27686_15_gram1416_run : box27686_15_gram1415_left.bind (run row27686Orientation.signs 6 0x21303210213032a7a3717031) = box27686_15_gram1416_run0 :=
  box27686_15_gram1416_run0_eq

private def box27686_15_gram1416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1416_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram1416_left : Option (Grid 12) := box27686_15_gram1416_leftRows.map Grid.ofRows
private theorem box27686_15_gram1416_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1416_run0 0 0 1 10 (125781897624851) false = box27686_15_gram1416_left := by decide +kernel

private def box27686_15_gram1416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1416_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram1416_right : Option (Grid 12) := box27686_15_gram1416_rightRows.map Grid.ofRows
private theorem box27686_15_gram1416_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1416_run0 0 0 1 10 (125781897624851) true = box27686_15_gram1416_right := by decide +kernel

private def box27686_15_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1416_left.bind (run row27686Orientation.signs 32 0x826186b996b8967561758621762182a0984061a576a29571a271a62121309753615252a1a271a0519541503184a08490327098302130849352738073914387a15471537170515431403132a043a787a3a07375a1a471a371a271a051))).map Grid.toRows)
private def box27686_15_gram1417_run0 : Option (Grid 12) := box27686_15_gram1417_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1417_run0_eq : (box27686_15_gram1416_left.bind (run row27686Orientation.signs 32 0x826186b996b8967561758621762182a0984061a576a29571a271a62121309753615252a1a271a0519541503184a08490327098302130849352738073914387a15471537170515431403132a043a787a3a07375a1a471a371a271a051)) = box27686_15_gram1417_run0 := by decide +kernel

private def box27686_15_gram1417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1417_run0.bind (run row27686Orientation.signs 14 0x826186b996b8967561758621762182a0984061a576a29571a271a621))).map Grid.toRows)
private def box27686_15_gram1417_run32 : Option (Grid 12) := box27686_15_gram1417_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1417_run32_eq : (box27686_15_gram1417_run0.bind (run row27686Orientation.signs 14 0x826186b996b8967561758621762182a0984061a576a29571a271a621)) = box27686_15_gram1417_run32 := by decide +kernel

private theorem box27686_15_gram1417_run : box27686_15_gram1416_left.bind (run row27686Orientation.signs 46 0x826186b996b8967561758621762182a0984061a576a29571a271a62121309753615252a1a271a0519541503184a08490327098302130849352738073914387a15471537170515431403132a043a787a3a07375a1a471a371a271a051) = box27686_15_gram1417_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x826186b996b8967561758621762182a0984061a576a29571a271a62121309753615252a1a271a0519541503184a08490327098302130849352738073914387a15471537170515431403132a043a787a3a07375a1a471a371a271a051 box27686_15_gram1417_run0_eq (box27686_15_gram1417_run32_eq)

def box27686_15_gram1417 : Tree 12 := .close 46 0x826186b996b8967561758621762182a0984061a576a29571a271a62121309753615252a1a271a0519541503184a08490327098302130849352738073914387a15471537170515431403132a043a787a3a07375a1a471a371a271a051
private theorem box27686_15_gram1417_checked : box27686_15_gram1417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1416_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1417_run (by decide +kernel)

private def box27686_15_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1416_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_15_gram1418_run0 : Option (Grid 12) := box27686_15_gram1418_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1418_run0_eq : (box27686_15_gram1416_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271)) = box27686_15_gram1418_run0 := by decide +kernel

private theorem box27686_15_gram1418_run : box27686_15_gram1416_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271) = box27686_15_gram1418_run0 :=
  box27686_15_gram1418_run0_eq

def box27686_15_gram1418 : Tree 12 := .close 9 0x312021a7a2712130321032a721a7a371a271
private theorem box27686_15_gram1418_checked : box27686_15_gram1418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1416_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1418_run (by decide +kernel)

def box27686_15_gram1416 : Tree 12 := .split 6 0x21303210213032a7a3717031 1 10 (125781897624851) box27686_15_gram1417 box27686_15_gram1418
private theorem box27686_15_gram1416_checked : box27686_15_gram1416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1415_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1416_run box27686_15_gram1416_left_eq box27686_15_gram1416_right_eq box27686_15_gram1417_checked box27686_15_gram1418_checked

private def box27686_15_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1415_right.bind (run row27686Orientation.signs 32 0x819798b686a587a385a38573a65387a281a2a382a372a6719671a2718761826176212130321086b996756375617582a3a37276219840213063203210975376a261529571a27152714051954154315231503184a082a084909830213032a78493a07380739143a372a37163715371437175317031))).map Grid.toRows)
private def box27686_15_gram1419_run0 : Option (Grid 12) := box27686_15_gram1419_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1419_run0_eq : (box27686_15_gram1415_right.bind (run row27686Orientation.signs 32 0x819798b686a587a385a38573a65387a281a2a382a372a6719671a2718761826176212130321086b996756375617582a3a37276219840213063203210975376a261529571a27152714051954154315231503184a082a084909830213032a78493a07380739143a372a37163715371437175317031)) = box27686_15_gram1419_run0 := by decide +kernel

private def box27686_15_gram1419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1419_run0.bind (run row27686Orientation.signs 26 0x819798b686a587a385a38573a65387a281a2a382a372a6719671a2718761826176212130321086b996756375617582a3a3727621))).map Grid.toRows)
private def box27686_15_gram1419_run32 : Option (Grid 12) := box27686_15_gram1419_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1419_run32_eq : (box27686_15_gram1419_run0.bind (run row27686Orientation.signs 26 0x819798b686a587a385a38573a65387a281a2a382a372a6719671a2718761826176212130321086b996756375617582a3a3727621)) = box27686_15_gram1419_run32 := by decide +kernel

private theorem box27686_15_gram1419_run : box27686_15_gram1415_right.bind (run row27686Orientation.signs 58 0x819798b686a587a385a38573a65387a281a2a382a372a6719671a2718761826176212130321086b996756375617582a3a37276219840213063203210975376a261529571a27152714051954154315231503184a082a084909830213032a78493a07380739143a372a37163715371437175317031) = box27686_15_gram1419_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x819798b686a587a385a38573a65387a281a2a382a372a6719671a2718761826176212130321086b996756375617582a3a37276219840213063203210975376a261529571a27152714051954154315231503184a082a084909830213032a78493a07380739143a372a37163715371437175317031 box27686_15_gram1419_run0_eq (box27686_15_gram1419_run32_eq)

def box27686_15_gram1419 : Tree 12 := .close 58 0x819798b686a587a385a38573a65387a281a2a382a372a6719671a2718761826176212130321086b996756375617582a3a37276219840213063203210975376a261529571a27152714051954154315231503184a082a084909830213032a78493a07380739143a372a37163715371437175317031
private theorem box27686_15_gram1419_checked : box27686_15_gram1419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1415_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1419_run (by decide +kernel)

def box27686_15_gram1415 : Tree 12 := .split 16 0x3210a271a051405150312130321054715371213032a7504375a1a471a3714371 3 7 (123081713476176) box27686_15_gram1416 box27686_15_gram1419
private theorem box27686_15_gram1415_checked : box27686_15_gram1415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1414_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1415_run box27686_15_gram1415_left_eq box27686_15_gram1415_right_eq box27686_15_gram1416_checked box27686_15_gram1419_checked

private def box27686_15_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1414_right.bind (run row27686Orientation.signs 13 0x10a3a372a271321021a7a2712130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_15_gram1420_run0 : Option (Grid 12) := box27686_15_gram1420_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1420_run0_eq : (box27686_15_gram1414_right.bind (run row27686Orientation.signs 13 0x10a3a372a271321021a7a2712130321021a7a271213032a7a371)) = box27686_15_gram1420_run0 := by decide +kernel

private theorem box27686_15_gram1420_run : box27686_15_gram1414_right.bind (run row27686Orientation.signs 13 0x10a3a372a271321021a7a2712130321021a7a271213032a7a371) = box27686_15_gram1420_run0 :=
  box27686_15_gram1420_run0_eq

def box27686_15_gram1420 : Tree 12 := .close 13 0x10a3a372a271321021a7a2712130321021a7a271213032a7a371
private theorem box27686_15_gram1420_checked : box27686_15_gram1420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1414_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1420_run (by decide +kernel)

def box27686_15_gram1414 : Tree 12 := .split 0 0x0 1 7 (-37629730633206) box27686_15_gram1415 box27686_15_gram1420
private theorem box27686_15_gram1414_checked : box27686_15_gram1414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1413_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1414_run box27686_15_gram1414_left_eq box27686_15_gram1414_right_eq box27686_15_gram1415_checked box27686_15_gram1420_checked

private def box27686_15_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1413_right.bind (run row27686Orientation.signs 3 0x213032a7a351))).map Grid.toRows)
private def box27686_15_gram1421_run0 : Option (Grid 12) := box27686_15_gram1421_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1421_run0_eq : (box27686_15_gram1413_right.bind (run row27686Orientation.signs 3 0x213032a7a351)) = box27686_15_gram1421_run0 := by decide +kernel

private theorem box27686_15_gram1421_run : box27686_15_gram1413_right.bind (run row27686Orientation.signs 3 0x213032a7a351) = box27686_15_gram1421_run0 :=
  box27686_15_gram1421_run0_eq

private def box27686_15_gram1421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1421_run0 0 0 1 7 (-37629730633206) false).map Grid.toRows)
private def box27686_15_gram1421_left : Option (Grid 12) := box27686_15_gram1421_leftRows.map Grid.ofRows
private theorem box27686_15_gram1421_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1421_run0 0 0 1 7 (-37629730633206) false = box27686_15_gram1421_left := by decide +kernel

private def box27686_15_gram1421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1421_run0 0 0 1 7 (-37629730633206) true).map Grid.toRows)
private def box27686_15_gram1421_right : Option (Grid 12) := box27686_15_gram1421_rightRows.map Grid.ofRows
private theorem box27686_15_gram1421_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1421_run0 0 0 1 7 (-37629730633206) true = box27686_15_gram1421_right := by decide +kernel

private def box27686_15_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1421_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210))).map Grid.toRows)
private def box27686_15_gram1422_run0 : Option (Grid 12) := box27686_15_gram1422_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1422_run0_eq : (box27686_15_gram1421_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210)) = box27686_15_gram1422_run0 := by decide +kernel

private theorem box27686_15_gram1422_run : box27686_15_gram1421_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210) = box27686_15_gram1422_run0 :=
  box27686_15_gram1422_run0_eq

def box27686_15_gram1422 : Tree 12 := .close 7 0x312032a721a7a371a27121303210
private theorem box27686_15_gram1422_checked : box27686_15_gram1422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1421_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1422_run (by decide +kernel)

private def box27686_15_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1421_right.bind (run row27686Orientation.signs 3 0x321021a7a271))).map Grid.toRows)
private def box27686_15_gram1423_run0 : Option (Grid 12) := box27686_15_gram1423_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1423_run0_eq : (box27686_15_gram1421_right.bind (run row27686Orientation.signs 3 0x321021a7a271)) = box27686_15_gram1423_run0 := by decide +kernel

private theorem box27686_15_gram1423_run : box27686_15_gram1421_right.bind (run row27686Orientation.signs 3 0x321021a7a271) = box27686_15_gram1423_run0 :=
  box27686_15_gram1423_run0_eq

def box27686_15_gram1423 : Tree 12 := .close 3 0x321021a7a271
private theorem box27686_15_gram1423_checked : box27686_15_gram1423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1421_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1423_run (by decide +kernel)

def box27686_15_gram1421 : Tree 12 := .split 3 0x213032a7a351 1 7 (-37629730633206) box27686_15_gram1422 box27686_15_gram1423
private theorem box27686_15_gram1421_checked : box27686_15_gram1421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1413_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1421_run box27686_15_gram1421_left_eq box27686_15_gram1421_right_eq box27686_15_gram1422_checked box27686_15_gram1423_checked

def box27686_15_gram1413 : Tree 12 := .split 5 0x3210a273213032a7a371 1 10 (137347822306155) box27686_15_gram1414 box27686_15_gram1421
private theorem box27686_15_gram1413_checked : box27686_15_gram1413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1412_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1413_run box27686_15_gram1413_left_eq box27686_15_gram1413_right_eq box27686_15_gram1414_checked box27686_15_gram1421_checked

private def box27686_15_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1412_right.bind (run row27686Orientation.signs 30 0xa372a25152312130321032a7a3212130321032a7a3212130321032a7a271a3212130321032a7a32121303210a27121303210a273213032a7a273a371))).map Grid.toRows)
private def box27686_15_gram1424_run0 : Option (Grid 12) := box27686_15_gram1424_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1424_run0_eq : (box27686_15_gram1412_right.bind (run row27686Orientation.signs 30 0xa372a25152312130321032a7a3212130321032a7a3212130321032a7a271a3212130321032a7a32121303210a27121303210a273213032a7a273a371)) = box27686_15_gram1424_run0 := by decide +kernel

private theorem box27686_15_gram1424_run : box27686_15_gram1412_right.bind (run row27686Orientation.signs 30 0xa372a25152312130321032a7a3212130321032a7a3212130321032a7a271a3212130321032a7a32121303210a27121303210a273213032a7a273a371) = box27686_15_gram1424_run0 :=
  box27686_15_gram1424_run0_eq

def box27686_15_gram1424 : Tree 12 := .close 30 0xa372a25152312130321032a7a3212130321032a7a3212130321032a7a271a3212130321032a7a32121303210a27121303210a273213032a7a273a371
private theorem box27686_15_gram1424_checked : box27686_15_gram1424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1412_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1424_run (by decide +kernel)

def box27686_15_gram1412 : Tree 12 := .split 0 0x0 3 7 (135033378750147) box27686_15_gram1413 box27686_15_gram1424
private theorem box27686_15_gram1412_checked : box27686_15_gram1412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1410_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1412_run box27686_15_gram1412_left_eq box27686_15_gram1412_right_eq box27686_15_gram1413_checked box27686_15_gram1424_checked

def box27686_15_gram1410 : Tree 12 := .split 0 0x0 1 7 (-53570885773292) box27686_15_gram1411 box27686_15_gram1412
private theorem box27686_15_gram1410_checked : box27686_15_gram1410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1409_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1410_run box27686_15_gram1410_left_eq box27686_15_gram1410_right_eq box27686_15_gram1411_checked box27686_15_gram1412_checked

private def box27686_15_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1409_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_15_gram1425_run0 : Option (Grid 12) := box27686_15_gram1425_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1425_run0_eq : (box27686_15_gram1409_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_15_gram1425_run0 := by decide +kernel

private theorem box27686_15_gram1425_run : box27686_15_gram1409_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_15_gram1425_run0 :=
  box27686_15_gram1425_run0_eq

def box27686_15_gram1425 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_15_gram1425_checked : box27686_15_gram1425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1409_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1425_run (by decide +kernel)

def box27686_15_gram1409 : Tree 12 := .split 0 0x0 1 10 (160479671668762) box27686_15_gram1410 box27686_15_gram1425
private theorem box27686_15_gram1409_checked : box27686_15_gram1409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1408_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1409_run box27686_15_gram1409_left_eq box27686_15_gram1409_right_eq box27686_15_gram1410_checked box27686_15_gram1425_checked

private def box27686_15_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1408_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_15_gram1426_run0 : Option (Grid 12) := box27686_15_gram1426_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1426_run0_eq : (box27686_15_gram1408_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_15_gram1426_run0 := by decide +kernel

private theorem box27686_15_gram1426_run : box27686_15_gram1408_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_15_gram1426_run0 :=
  box27686_15_gram1426_run0_eq

def box27686_15_gram1426 : Tree 12 := .close 1 0x7043
private theorem box27686_15_gram1426_checked : box27686_15_gram1426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1408_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1426_run (by decide +kernel)

def box27686_15_gram1408 : Tree 12 := .split 0 0x0 3 7 (158936709298090) box27686_15_gram1409 box27686_15_gram1426
private theorem box27686_15_gram1408_checked : box27686_15_gram1408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1406_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1408_run box27686_15_gram1408_left_eq box27686_15_gram1408_right_eq box27686_15_gram1409_checked box27686_15_gram1426_checked

def box27686_15_gram1406 : Tree 12 := .split 0 0x0 1 7 (-85453196053464) box27686_15_gram1407 box27686_15_gram1408
theorem box27686_15_gram1406_checked : box27686_15_gram1406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1340_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1406_run box27686_15_gram1406_left_eq box27686_15_gram1406_right_eq box27686_15_gram1407_checked box27686_15_gram1408_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
