module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_10_gram1064_run : box17503_10_gram1063_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1063_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1063_left

private def box17503_10_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1063_left 0 0 8 10 (-48642364048421) false).map Grid.toRows)
private def box17503_10_gram1064_left : Option (Grid 11) := box17503_10_gram1064_leftRows.map Grid.ofRows
private theorem box17503_10_gram1064_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1063_left 0 0 8 10 (-48642364048421) false = box17503_10_gram1064_left := by decide +kernel

private def box17503_10_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1063_left 0 0 8 10 (-48642364048421) true).map Grid.toRows)
private def box17503_10_gram1064_right : Option (Grid 11) := box17503_10_gram1064_rightRows.map Grid.ofRows
private theorem box17503_10_gram1064_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1063_left 0 0 8 10 (-48642364048421) true = box17503_10_gram1064_right := by decide +kernel

private theorem box17503_10_gram1065_run : box17503_10_gram1064_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1064_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1064_left

private def box17503_10_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1064_left 0 0 1 8 (53122524400617) false).map Grid.toRows)
private def box17503_10_gram1065_left : Option (Grid 11) := box17503_10_gram1065_leftRows.map Grid.ofRows
private theorem box17503_10_gram1065_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1064_left 0 0 1 8 (53122524400617) false = box17503_10_gram1065_left := by decide +kernel

private def box17503_10_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1064_left 0 0 1 8 (53122524400617) true).map Grid.toRows)
private def box17503_10_gram1065_right : Option (Grid 11) := box17503_10_gram1065_rightRows.map Grid.ofRows
private theorem box17503_10_gram1065_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1064_left 0 0 1 8 (53122524400617) true = box17503_10_gram1065_right := by decide +kernel

private def box17503_10_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1065_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a0418041403184a0a18043104381a081a071403184a143817081))).map Grid.toRows)
private def box17503_10_gram1066_run0 : Option (Grid 11) := box17503_10_gram1066_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1066_run0_eq : (box17503_10_gram1065_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a0418041403184a0a18043104381a081a071403184a143817081)) = box17503_10_gram1066_run0 := by decide +kernel

private def box17503_10_gram1066_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1066_run0.bind (run row17503Orientation.signs 8 0x8041403184a043104381a0418041403184a0a180))).map Grid.toRows)
private def box17503_10_gram1066_run8 : Option (Grid 11) := box17503_10_gram1066_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1066_run8_eq : (box17503_10_gram1066_run0.bind (run row17503Orientation.signs 8 0x8041403184a043104381a0418041403184a0a180)) = box17503_10_gram1066_run8 := by decide +kernel

private def box17503_10_gram1066_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1066_run8.bind (run row17503Orientation.signs 2 0x80414031))).map Grid.toRows)
private def box17503_10_gram1066_run16 : Option (Grid 11) := box17503_10_gram1066_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1066_run16_eq : (box17503_10_gram1066_run8.bind (run row17503Orientation.signs 2 0x80414031)) = box17503_10_gram1066_run16 := by decide +kernel

private theorem box17503_10_gram1066_run : box17503_10_gram1065_left.bind (run row17503Orientation.signs 18 0x8041403184a043104381a0418041403184a0a18043104381a081a071403184a143817081) = box17503_10_gram1066_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8041403184a043104381a0418041403184a0a18043104381a081a071403184a143817081 box17503_10_gram1066_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8041403184a043104381a0418041403184a0a180 box17503_10_gram1066_run8_eq (box17503_10_gram1066_run16_eq))

def box17503_10_gram1066 : Tree 11 := .close 18 0x8041403184a043104381a0418041403184a0a18043104381a081a071403184a143817081
private theorem box17503_10_gram1066_checked : box17503_10_gram1066.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1065_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1066_run (by decide +kernel)

private def box17503_10_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1065_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram1067_run0 : Option (Grid 11) := box17503_10_gram1067_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1067_run0_eq : (box17503_10_gram1065_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram1067_run0 := by decide +kernel

private theorem box17503_10_gram1067_run : box17503_10_gram1065_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram1067_run0 :=
  box17503_10_gram1067_run0_eq

private def box17503_10_gram1067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1067_run0 0 0 1 10 (123794306852360) false).map Grid.toRows)
private def box17503_10_gram1067_left : Option (Grid 11) := box17503_10_gram1067_leftRows.map Grid.ofRows
private theorem box17503_10_gram1067_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1067_run0 0 0 1 10 (123794306852360) false = box17503_10_gram1067_left := by decide +kernel

private def box17503_10_gram1067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1067_run0 0 0 1 10 (123794306852360) true).map Grid.toRows)
private def box17503_10_gram1067_right : Option (Grid 11) := box17503_10_gram1067_rightRows.map Grid.ofRows
private theorem box17503_10_gram1067_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1067_run0 0 0 1 10 (123794306852360) true = box17503_10_gram1067_right := by decide +kernel

private def box17503_10_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1067_left.bind (run row17503Orientation.signs 8 0x82a1a2102130321021a0a081a04140814031438184a1))).map Grid.toRows)
private def box17503_10_gram1068_run0 : Option (Grid 11) := box17503_10_gram1068_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1068_run0_eq : (box17503_10_gram1067_left.bind (run row17503Orientation.signs 8 0x82a1a2102130321021a0a081a04140814031438184a1)) = box17503_10_gram1068_run0 := by decide +kernel

private def box17503_10_gram1068_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1068_run0.bind (run row17503Orientation.signs 3 0x82a1a2102130))).map Grid.toRows)
private def box17503_10_gram1068_run8 : Option (Grid 11) := box17503_10_gram1068_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1068_run8_eq : (box17503_10_gram1068_run0.bind (run row17503Orientation.signs 3 0x82a1a2102130)) = box17503_10_gram1068_run8 := by decide +kernel

private theorem box17503_10_gram1068_run : box17503_10_gram1067_left.bind (run row17503Orientation.signs 11 0x82a1a2102130321021a0a081a04140814031438184a1) = box17503_10_gram1068_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x82a1a2102130321021a0a081a04140814031438184a1 box17503_10_gram1068_run0_eq (box17503_10_gram1068_run8_eq)

private def box17503_10_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1068_run8 0 0 8 10 (-73693011649734) false).map Grid.toRows)
private def box17503_10_gram1068_left : Option (Grid 11) := box17503_10_gram1068_leftRows.map Grid.ofRows
private theorem box17503_10_gram1068_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1068_run8 0 0 8 10 (-73693011649734) false = box17503_10_gram1068_left := by decide +kernel

private def box17503_10_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1068_run8 0 0 8 10 (-73693011649734) true).map Grid.toRows)
private def box17503_10_gram1068_right : Option (Grid 11) := box17503_10_gram1068_rightRows.map Grid.ofRows
private theorem box17503_10_gram1068_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1068_run8 0 0 8 10 (-73693011649734) true = box17503_10_gram1068_right := by decide +kernel

private def box17503_10_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1068_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a084a0a2854081904184a082a0a285408184a0))).map Grid.toRows)
private def box17503_10_gram1069_run0 : Option (Grid 11) := box17503_10_gram1069_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1069_run0_eq : (box17503_10_gram1068_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a084a0a2854081904184a082a0a285408184a0)) = box17503_10_gram1069_run0 := by decide +kernel

private def box17503_10_gram1069_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1069_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a084a0))).map Grid.toRows)
private def box17503_10_gram1069_run8 : Option (Grid 11) := box17503_10_gram1069_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1069_run8_eq : (box17503_10_gram1069_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a084a0)) = box17503_10_gram1069_run8 := by decide +kernel

private theorem box17503_10_gram1069_run : box17503_10_gram1068_left.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a28582a084a0a2854081904184a082a0a285408184a0) = box17503_10_gram1069_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a084a0a2854081904184a082a0a285408184a0 box17503_10_gram1069_run0_eq (box17503_10_gram1069_run8_eq)

private def box17503_10_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1069_run8 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram1069_left : Option (Grid 11) := box17503_10_gram1069_leftRows.map Grid.ofRows
private theorem box17503_10_gram1069_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1069_run8 0 0 1 8 (77426478609897) false = box17503_10_gram1069_left := by decide +kernel

private def box17503_10_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1069_run8 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram1069_right : Option (Grid 11) := box17503_10_gram1069_rightRows.map Grid.ofRows
private theorem box17503_10_gram1069_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1069_run8 0 0 1 8 (77426478609897) true = box17503_10_gram1069_right := by decide +kernel

private def box17503_10_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1069_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_10_gram1070_run0 : Option (Grid 11) := box17503_10_gram1070_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1070_run0_eq : (box17503_10_gram1069_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_10_gram1070_run0 := by decide +kernel

private theorem box17503_10_gram1070_run : box17503_10_gram1069_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_10_gram1070_run0 :=
  box17503_10_gram1070_run0_eq

def box17503_10_gram1070 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_10_gram1070_checked : box17503_10_gram1070.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1069_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1070_run (by decide +kernel)

private def box17503_10_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1069_right.bind (run row17503Orientation.signs 8 0x841040989062603292a1a98184a032402130431042982198a2859184924392a1a98193814381408184a082a042a032a043109184a381a08140818031))).map Grid.toRows)
private def box17503_10_gram1071_run0 : Option (Grid 11) := box17503_10_gram1071_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1071_run0_eq : (box17503_10_gram1069_right.bind (run row17503Orientation.signs 8 0x841040989062603292a1a98184a032402130431042982198a2859184924392a1a98193814381408184a082a042a032a043109184a381a08140818031)) = box17503_10_gram1071_run0 := by decide +kernel

private def box17503_10_gram1071_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1071_run0.bind (run row17503Orientation.signs 8 0x841040989062603292a1a98184a032402130431042982198a2859184924392a1a98193814381408184a082a0))).map Grid.toRows)
private def box17503_10_gram1071_run8 : Option (Grid 11) := box17503_10_gram1071_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1071_run8_eq : (box17503_10_gram1071_run0.bind (run row17503Orientation.signs 8 0x841040989062603292a1a98184a032402130431042982198a2859184924392a1a98193814381408184a082a0)) = box17503_10_gram1071_run8 := by decide +kernel

private def box17503_10_gram1071_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1071_run8.bind (run row17503Orientation.signs 8 0x841040989062603292a1a98184a032402130431042982198a2859184))).map Grid.toRows)
private def box17503_10_gram1071_run16 : Option (Grid 11) := box17503_10_gram1071_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1071_run16_eq : (box17503_10_gram1071_run8.bind (run row17503Orientation.signs 8 0x841040989062603292a1a98184a032402130431042982198a2859184)) = box17503_10_gram1071_run16 := by decide +kernel

private def box17503_10_gram1071_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1071_run16.bind (run row17503Orientation.signs 6 0x841040989062603292a1a981))).map Grid.toRows)
private def box17503_10_gram1071_run24 : Option (Grid 11) := box17503_10_gram1071_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1071_run24_eq : (box17503_10_gram1071_run16.bind (run row17503Orientation.signs 6 0x841040989062603292a1a981)) = box17503_10_gram1071_run24 := by decide +kernel

private theorem box17503_10_gram1071_run : box17503_10_gram1069_right.bind (run row17503Orientation.signs 30 0x841040989062603292a1a98184a032402130431042982198a2859184924392a1a98193814381408184a082a042a032a043109184a381a08140818031) = box17503_10_gram1071_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x841040989062603292a1a98184a032402130431042982198a2859184924392a1a98193814381408184a082a042a032a043109184a381a08140818031 box17503_10_gram1071_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x841040989062603292a1a98184a032402130431042982198a2859184924392a1a98193814381408184a082a0 box17503_10_gram1071_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x841040989062603292a1a98184a032402130431042982198a2859184 box17503_10_gram1071_run16_eq (box17503_10_gram1071_run24_eq)))

def box17503_10_gram1071 : Tree 11 := .close 30 0x841040989062603292a1a98184a032402130431042982198a2859184924392a1a98193814381408184a082a042a032a043109184a381a08140818031
private theorem box17503_10_gram1071_checked : box17503_10_gram1071.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1069_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1071_run (by decide +kernel)

def box17503_10_gram1069 : Tree 11 := .split 15 0xa28582a0a28582a0a28582a084a0a2854081904184a082a0a285408184a0 1 8 (77426478609897) box17503_10_gram1070 box17503_10_gram1071
private theorem box17503_10_gram1069_checked : box17503_10_gram1069.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1068_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1069_run box17503_10_gram1069_left_eq box17503_10_gram1069_right_eq box17503_10_gram1070_checked box17503_10_gram1071_checked

private def box17503_10_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1068_right.bind (run row17503Orientation.signs 2 0x81a787a1))).map Grid.toRows)
private def box17503_10_gram1072_run0 : Option (Grid 11) := box17503_10_gram1072_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1072_run0_eq : (box17503_10_gram1068_right.bind (run row17503Orientation.signs 2 0x81a787a1)) = box17503_10_gram1072_run0 := by decide +kernel

private theorem box17503_10_gram1072_run : box17503_10_gram1068_right.bind (run row17503Orientation.signs 2 0x81a787a1) = box17503_10_gram1072_run0 :=
  box17503_10_gram1072_run0_eq

def box17503_10_gram1072 : Tree 11 := .close 2 0x81a787a1
private theorem box17503_10_gram1072_checked : box17503_10_gram1072.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1068_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1072_run (by decide +kernel)

def box17503_10_gram1068 : Tree 11 := .split 11 0x82a1a2102130321021a0a081a04140814031438184a1 8 10 (-73693011649734) box17503_10_gram1069 box17503_10_gram1072
private theorem box17503_10_gram1068_checked : box17503_10_gram1068.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1067_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1068_run box17503_10_gram1068_left_eq box17503_10_gram1068_right_eq box17503_10_gram1069_checked box17503_10_gram1072_checked

private def box17503_10_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1067_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_10_gram1073_run0 : Option (Grid 11) := box17503_10_gram1073_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1073_run0_eq : (box17503_10_gram1067_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_10_gram1073_run0 := by decide +kernel

private theorem box17503_10_gram1073_run : box17503_10_gram1067_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_10_gram1073_run0 :=
  box17503_10_gram1073_run0_eq

private def box17503_10_gram1073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1073_run0 0 0 8 10 (-73693011649734) false).map Grid.toRows)
private def box17503_10_gram1073_left : Option (Grid 11) := box17503_10_gram1073_leftRows.map Grid.ofRows
private theorem box17503_10_gram1073_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1073_run0 0 0 8 10 (-73693011649734) false = box17503_10_gram1073_left := by decide +kernel

private def box17503_10_gram1073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1073_run0 0 0 8 10 (-73693011649734) true).map Grid.toRows)
private def box17503_10_gram1073_right : Option (Grid 11) := box17503_10_gram1073_rightRows.map Grid.ofRows
private theorem box17503_10_gram1073_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1073_run0 0 0 8 10 (-73693011649734) true = box17503_10_gram1073_right := by decide +kernel

private theorem box17503_10_gram1074_run : box17503_10_gram1073_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1073_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1073_left

private def box17503_10_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1073_left 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram1074_left : Option (Grid 11) := box17503_10_gram1074_leftRows.map Grid.ofRows
private theorem box17503_10_gram1074_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1073_left 0 0 1 8 (77426478609897) false = box17503_10_gram1074_left := by decide +kernel

private def box17503_10_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1073_left 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram1074_right : Option (Grid 11) := box17503_10_gram1074_rightRows.map Grid.ofRows
private theorem box17503_10_gram1074_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1073_left 0 0 1 8 (77426478609897) true = box17503_10_gram1074_right := by decide +kernel

private def box17503_10_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1074_left.bind (run row17503Orientation.signs 8 0x90529281908180419231403184a082a032a021a09580a3404310a28593849184908443814081904184a082a0a25050a850a240a1a0818031))).map Grid.toRows)
private def box17503_10_gram1075_run0 : Option (Grid 11) := box17503_10_gram1075_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1075_run0_eq : (box17503_10_gram1074_left.bind (run row17503Orientation.signs 8 0x90529281908180419231403184a082a032a021a09580a3404310a28593849184908443814081904184a082a0a25050a850a240a1a0818031)) = box17503_10_gram1075_run0 := by decide +kernel

private def box17503_10_gram1075_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1075_run0.bind (run row17503Orientation.signs 8 0x90529281908180419231403184a082a032a021a09580a3404310a285938491849084438140819041))).map Grid.toRows)
private def box17503_10_gram1075_run8 : Option (Grid 11) := box17503_10_gram1075_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1075_run8_eq : (box17503_10_gram1075_run0.bind (run row17503Orientation.signs 8 0x90529281908180419231403184a082a032a021a09580a3404310a285938491849084438140819041)) = box17503_10_gram1075_run8 := by decide +kernel

private def box17503_10_gram1075_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1075_run8.bind (run row17503Orientation.signs 8 0x90529281908180419231403184a082a032a021a09580a340))).map Grid.toRows)
private def box17503_10_gram1075_run16 : Option (Grid 11) := box17503_10_gram1075_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1075_run16_eq : (box17503_10_gram1075_run8.bind (run row17503Orientation.signs 8 0x90529281908180419231403184a082a032a021a09580a340)) = box17503_10_gram1075_run16 := by decide +kernel

private def box17503_10_gram1075_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1075_run16.bind (run row17503Orientation.signs 4 0x9052928190818041))).map Grid.toRows)
private def box17503_10_gram1075_run24 : Option (Grid 11) := box17503_10_gram1075_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1075_run24_eq : (box17503_10_gram1075_run16.bind (run row17503Orientation.signs 4 0x9052928190818041)) = box17503_10_gram1075_run24 := by decide +kernel

private theorem box17503_10_gram1075_run : box17503_10_gram1074_left.bind (run row17503Orientation.signs 28 0x90529281908180419231403184a082a032a021a09580a3404310a28593849184908443814081904184a082a0a25050a850a240a1a0818031) = box17503_10_gram1075_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90529281908180419231403184a082a032a021a09580a3404310a28593849184908443814081904184a082a0a25050a850a240a1a0818031 box17503_10_gram1075_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90529281908180419231403184a082a032a021a09580a3404310a285938491849084438140819041 box17503_10_gram1075_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x90529281908180419231403184a082a032a021a09580a340 box17503_10_gram1075_run16_eq (box17503_10_gram1075_run24_eq)))

def box17503_10_gram1075 : Tree 11 := .close 28 0x90529281908180419231403184a082a032a021a09580a3404310a28593849184908443814081904184a082a0a25050a850a240a1a0818031
private theorem box17503_10_gram1075_checked : box17503_10_gram1075.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1074_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1075_run (by decide +kernel)

private def box17503_10_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1074_right.bind (run row17503Orientation.signs 8 0x51989184408184a051a84081904184a051a050a8a08140818031))).map Grid.toRows)
private def box17503_10_gram1076_run0 : Option (Grid 11) := box17503_10_gram1076_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1076_run0_eq : (box17503_10_gram1074_right.bind (run row17503Orientation.signs 8 0x51989184408184a051a84081904184a051a050a8a08140818031)) = box17503_10_gram1076_run0 := by decide +kernel

private def box17503_10_gram1076_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1076_run0.bind (run row17503Orientation.signs 5 0x51989184408184a051a8))).map Grid.toRows)
private def box17503_10_gram1076_run8 : Option (Grid 11) := box17503_10_gram1076_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1076_run8_eq : (box17503_10_gram1076_run0.bind (run row17503Orientation.signs 5 0x51989184408184a051a8)) = box17503_10_gram1076_run8 := by decide +kernel

private theorem box17503_10_gram1076_run : box17503_10_gram1074_right.bind (run row17503Orientation.signs 13 0x51989184408184a051a84081904184a051a050a8a08140818031) = box17503_10_gram1076_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x51989184408184a051a84081904184a051a050a8a08140818031 box17503_10_gram1076_run0_eq (box17503_10_gram1076_run8_eq)

private def box17503_10_gram1076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1076_run8 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram1076_left : Option (Grid 11) := box17503_10_gram1076_leftRows.map Grid.ofRows
private theorem box17503_10_gram1076_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1076_run8 0 0 1 10 (136319630653016) false = box17503_10_gram1076_left := by decide +kernel

private def box17503_10_gram1076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1076_run8 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram1076_right : Option (Grid 11) := box17503_10_gram1076_rightRows.map Grid.ofRows
private theorem box17503_10_gram1076_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1076_run8 0 0 1 10 (136319630653016) true = box17503_10_gram1076_right := by decide +kernel

private def box17503_10_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1076_left.bind (run row17503Orientation.signs 8 0x905292a1a98121a09580a2859184908484a082a0a25050a850a2a081a251))).map Grid.toRows)
private def box17503_10_gram1077_run0 : Option (Grid 11) := box17503_10_gram1077_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1077_run0_eq : (box17503_10_gram1076_left.bind (run row17503Orientation.signs 8 0x905292a1a98121a09580a2859184908484a082a0a25050a850a2a081a251)) = box17503_10_gram1077_run0 := by decide +kernel

private def box17503_10_gram1077_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1077_run0.bind (run row17503Orientation.signs 7 0x905292a1a98121a09580a2859184))).map Grid.toRows)
private def box17503_10_gram1077_run8 : Option (Grid 11) := box17503_10_gram1077_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1077_run8_eq : (box17503_10_gram1077_run0.bind (run row17503Orientation.signs 7 0x905292a1a98121a09580a2859184)) = box17503_10_gram1077_run8 := by decide +kernel

private theorem box17503_10_gram1077_run : box17503_10_gram1076_left.bind (run row17503Orientation.signs 15 0x905292a1a98121a09580a2859184908484a082a0a25050a850a2a081a251) = box17503_10_gram1077_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x905292a1a98121a09580a2859184908484a082a0a25050a850a2a081a251 box17503_10_gram1077_run0_eq (box17503_10_gram1077_run8_eq)

def box17503_10_gram1077 : Tree 11 := .close 15 0x905292a1a98121a09580a2859184908484a082a0a25050a850a2a081a251
private theorem box17503_10_gram1077_checked : box17503_10_gram1077.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1076_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1077_run (by decide +kernel)

private def box17503_10_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1076_right.bind (run row17503Orientation.signs 8 0x809490524081923132a021a09580a2859184938182a0a251a341213032109084438184a021a051a8a041))).map Grid.toRows)
private def box17503_10_gram1078_run0 : Option (Grid 11) := box17503_10_gram1078_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1078_run0_eq : (box17503_10_gram1076_right.bind (run row17503Orientation.signs 8 0x809490524081923132a021a09580a2859184938182a0a251a341213032109084438184a021a051a8a041)) = box17503_10_gram1078_run0 := by decide +kernel

private def box17503_10_gram1078_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1078_run0.bind (run row17503Orientation.signs 8 0x809490524081923132a021a09580a2859184938182a0a251a341))).map Grid.toRows)
private def box17503_10_gram1078_run8 : Option (Grid 11) := box17503_10_gram1078_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1078_run8_eq : (box17503_10_gram1078_run0.bind (run row17503Orientation.signs 8 0x809490524081923132a021a09580a2859184938182a0a251a341)) = box17503_10_gram1078_run8 := by decide +kernel

private def box17503_10_gram1078_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1078_run8.bind (run row17503Orientation.signs 5 0x809490524081923132a0))).map Grid.toRows)
private def box17503_10_gram1078_run16 : Option (Grid 11) := box17503_10_gram1078_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1078_run16_eq : (box17503_10_gram1078_run8.bind (run row17503Orientation.signs 5 0x809490524081923132a0)) = box17503_10_gram1078_run16 := by decide +kernel

private theorem box17503_10_gram1078_run : box17503_10_gram1076_right.bind (run row17503Orientation.signs 21 0x809490524081923132a021a09580a2859184938182a0a251a341213032109084438184a021a051a8a041) = box17503_10_gram1078_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490524081923132a021a09580a2859184938182a0a251a341213032109084438184a021a051a8a041 box17503_10_gram1078_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490524081923132a021a09580a2859184938182a0a251a341 box17503_10_gram1078_run8_eq (box17503_10_gram1078_run16_eq))

def box17503_10_gram1078 : Tree 11 := .close 21 0x809490524081923132a021a09580a2859184938182a0a251a341213032109084438184a021a051a8a041
private theorem box17503_10_gram1078_checked : box17503_10_gram1078.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1076_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1078_run (by decide +kernel)

def box17503_10_gram1076 : Tree 11 := .split 13 0x51989184408184a051a84081904184a051a050a8a08140818031 1 10 (136319630653016) box17503_10_gram1077 box17503_10_gram1078
private theorem box17503_10_gram1076_checked : box17503_10_gram1076.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1074_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1076_run box17503_10_gram1076_left_eq box17503_10_gram1076_right_eq box17503_10_gram1077_checked box17503_10_gram1078_checked

def box17503_10_gram1074 : Tree 11 := .split 0 0x0 1 8 (77426478609897) box17503_10_gram1075 box17503_10_gram1076
private theorem box17503_10_gram1074_checked : box17503_10_gram1074.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1073_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1074_run box17503_10_gram1074_left_eq box17503_10_gram1074_right_eq box17503_10_gram1075_checked box17503_10_gram1076_checked

private def box17503_10_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1073_right.bind (run row17503Orientation.signs 8 0x908490a2403184a0a940a2859052a981438180419231403184a082a032a081a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a14031a25021304310321050a84381a0819041803184a081a021a040a1a081))).map Grid.toRows)
private def box17503_10_gram1079_run0 : Option (Grid 11) := box17503_10_gram1079_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1079_run0_eq : (box17503_10_gram1073_right.bind (run row17503Orientation.signs 8 0x908490a2403184a0a940a2859052a981438180419231403184a082a032a081a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a14031a25021304310321050a84381a0819041803184a081a021a040a1a081)) = box17503_10_gram1079_run0 := by decide +kernel

private def box17503_10_gram1079_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1079_run0.bind (run row17503Orientation.signs 8 0x908490a2403184a0a940a2859052a981438180419231403184a082a032a081a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a14031a25021304310321050a84381))).map Grid.toRows)
private def box17503_10_gram1079_run8 : Option (Grid 11) := box17503_10_gram1079_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1079_run8_eq : (box17503_10_gram1079_run0.bind (run row17503Orientation.signs 8 0x908490a2403184a0a940a2859052a981438180419231403184a082a032a081a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a14031a25021304310321050a84381)) = box17503_10_gram1079_run8 := by decide +kernel

private def box17503_10_gram1079_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1079_run8.bind (run row17503Orientation.signs 8 0x908490a2403184a0a940a2859052a981438180419231403184a082a032a081a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a285))).map Grid.toRows)
private def box17503_10_gram1079_run16 : Option (Grid 11) := box17503_10_gram1079_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1079_run16_eq : (box17503_10_gram1079_run8.bind (run row17503Orientation.signs 8 0x908490a2403184a0a940a2859052a981438180419231403184a082a032a081a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a285)) = box17503_10_gram1079_run16 := by decide +kernel

private def box17503_10_gram1079_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1079_run16.bind (run row17503Orientation.signs 8 0x908490a2403184a0a940a2859052a981438180419231403184a082a032a081a0958021304310321050a8a285938491849084))).map Grid.toRows)
private def box17503_10_gram1079_run24 : Option (Grid 11) := box17503_10_gram1079_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1079_run24_eq : (box17503_10_gram1079_run16.bind (run row17503Orientation.signs 8 0x908490a2403184a0a940a2859052a981438180419231403184a082a032a081a0958021304310321050a8a285938491849084)) = box17503_10_gram1079_run24 := by decide +kernel

private def box17503_10_gram1079_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1079_run24.bind (run row17503Orientation.signs 8 0x908490a2403184a0a940a2859052a981438180419231403184a082a032a081a09580))).map Grid.toRows)
private def box17503_10_gram1079_run32 : Option (Grid 11) := box17503_10_gram1079_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1079_run32_eq : (box17503_10_gram1079_run24.bind (run row17503Orientation.signs 8 0x908490a2403184a0a940a2859052a981438180419231403184a082a032a081a09580)) = box17503_10_gram1079_run32 := by decide +kernel

private def box17503_10_gram1079_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1079_run32.bind (run row17503Orientation.signs 8 0x908490a2403184a0a940a2859052a9814381))).map Grid.toRows)
private def box17503_10_gram1079_run40 : Option (Grid 11) := box17503_10_gram1079_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1079_run40_eq : (box17503_10_gram1079_run32.bind (run row17503Orientation.signs 8 0x908490a2403184a0a940a2859052a9814381)) = box17503_10_gram1079_run40 := by decide +kernel

private def box17503_10_gram1079_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1079_run40.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_10_gram1079_run48 : Option (Grid 11) := box17503_10_gram1079_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1079_run48_eq : (box17503_10_gram1079_run40.bind (run row17503Orientation.signs 1 0x9084)) = box17503_10_gram1079_run48 := by decide +kernel

private theorem box17503_10_gram1079_run : box17503_10_gram1073_right.bind (run row17503Orientation.signs 49 0x908490a2403184a0a940a2859052a981438180419231403184a082a032a081a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a14031a25021304310321050a84381a0819041803184a081a021a040a1a081) = box17503_10_gram1079_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x908490a2403184a0a940a2859052a981438180419231403184a082a032a081a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a14031a25021304310321050a84381a0819041803184a081a021a040a1a081 box17503_10_gram1079_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x908490a2403184a0a940a2859052a981438180419231403184a082a032a081a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a14031a25021304310321050a84381 box17503_10_gram1079_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x908490a2403184a0a940a2859052a981438180419231403184a082a032a081a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a285 box17503_10_gram1079_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x908490a2403184a0a940a2859052a981438180419231403184a082a032a081a0958021304310321050a8a285938491849084 box17503_10_gram1079_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x908490a2403184a0a940a2859052a981438180419231403184a082a032a081a09580 box17503_10_gram1079_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x908490a2403184a0a940a2859052a9814381 box17503_10_gram1079_run40_eq (box17503_10_gram1079_run48_eq))))))

def box17503_10_gram1079 : Tree 11 := .close 49 0x908490a2403184a0a940a2859052a981438180419231403184a082a032a081a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a14031a25021304310321050a84381a0819041803184a081a021a040a1a081
private theorem box17503_10_gram1079_checked : box17503_10_gram1079.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1073_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1079_run (by decide +kernel)

def box17503_10_gram1073 : Tree 11 := .split 1 0xa041 8 10 (-73693011649734) box17503_10_gram1074 box17503_10_gram1079
private theorem box17503_10_gram1073_checked : box17503_10_gram1073.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1067_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1073_run box17503_10_gram1073_left_eq box17503_10_gram1073_right_eq box17503_10_gram1074_checked box17503_10_gram1079_checked

def box17503_10_gram1067 : Tree 11 := .split 1 0x8031 1 10 (123794306852360) box17503_10_gram1068 box17503_10_gram1073
private theorem box17503_10_gram1067_checked : box17503_10_gram1067.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1065_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1067_run box17503_10_gram1067_left_eq box17503_10_gram1067_right_eq box17503_10_gram1068_checked box17503_10_gram1073_checked

def box17503_10_gram1065 : Tree 11 := .split 0 0x0 1 8 (53122524400617) box17503_10_gram1066 box17503_10_gram1067
private theorem box17503_10_gram1065_checked : box17503_10_gram1065.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1064_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1065_run box17503_10_gram1065_left_eq box17503_10_gram1065_right_eq box17503_10_gram1066_checked box17503_10_gram1067_checked

private def box17503_10_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1064_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_10_gram1080_run0 : Option (Grid 11) := box17503_10_gram1080_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1080_run0_eq : (box17503_10_gram1064_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_10_gram1080_run0 := by decide +kernel

private theorem box17503_10_gram1080_run : box17503_10_gram1064_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_10_gram1080_run0 :=
  box17503_10_gram1080_run0_eq

private def box17503_10_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1080_run0 0 0 1 8 (53122524400617) false).map Grid.toRows)
private def box17503_10_gram1080_left : Option (Grid 11) := box17503_10_gram1080_leftRows.map Grid.ofRows
private theorem box17503_10_gram1080_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1080_run0 0 0 1 8 (53122524400617) false = box17503_10_gram1080_left := by decide +kernel

private def box17503_10_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1080_run0 0 0 1 8 (53122524400617) true).map Grid.toRows)
private def box17503_10_gram1080_right : Option (Grid 11) := box17503_10_gram1080_rightRows.map Grid.ofRows
private theorem box17503_10_gram1080_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1080_run0 0 0 1 8 (53122524400617) true = box17503_10_gram1080_right := by decide +kernel

private def box17503_10_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1080_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081))).map Grid.toRows)
private def box17503_10_gram1081_run0 : Option (Grid 11) := box17503_10_gram1081_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1081_run0_eq : (box17503_10_gram1080_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081)) = box17503_10_gram1081_run0 := by decide +kernel

private theorem box17503_10_gram1081_run : box17503_10_gram1080_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081) = box17503_10_gram1081_run0 :=
  box17503_10_gram1081_run0_eq

def box17503_10_gram1081 : Tree 11 := .close 7 0x8041403184a0431040a14381a081
private theorem box17503_10_gram1081_checked : box17503_10_gram1081.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1080_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1081_run (by decide +kernel)

private def box17503_10_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1080_right.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a2103210a0418041403184a021a0a180431043818041403184a043104381a041403184a0a1802130431032104381a041403184a021a0a18043104381a041403184a0a180431040a14381a081a08384a18031))).map Grid.toRows)
private def box17503_10_gram1082_run0 : Option (Grid 11) := box17503_10_gram1082_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1082_run0_eq : (box17503_10_gram1080_right.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a2103210a0418041403184a021a0a180431043818041403184a043104381a041403184a0a1802130431032104381a041403184a021a0a18043104381a041403184a0a180431040a14381a081a08384a18031)) = box17503_10_gram1082_run0 := by decide +kernel

private def box17503_10_gram1082_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1082_run0.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a2103210a0418041403184a021a0a180431043818041403184a043104381a041403184a0a1802130431032104381a041403184a021a0a18043104381a041403184a0))).map Grid.toRows)
private def box17503_10_gram1082_run8 : Option (Grid 11) := box17503_10_gram1082_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1082_run8_eq : (box17503_10_gram1082_run0.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a2103210a0418041403184a021a0a180431043818041403184a043104381a041403184a0a1802130431032104381a041403184a021a0a18043104381a041403184a0)) = box17503_10_gram1082_run8 := by decide +kernel

private def box17503_10_gram1082_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1082_run8.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a2103210a0418041403184a021a0a180431043818041403184a043104381a041403184a0a1802130431032104381a0414031))).map Grid.toRows)
private def box17503_10_gram1082_run16 : Option (Grid 11) := box17503_10_gram1082_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1082_run16_eq : (box17503_10_gram1082_run8.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a2103210a0418041403184a021a0a180431043818041403184a043104381a041403184a0a1802130431032104381a0414031)) = box17503_10_gram1082_run16 := by decide +kernel

private def box17503_10_gram1082_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1082_run16.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a2103210a0418041403184a021a0a180431043818041403184a043104381a0414031))).map Grid.toRows)
private def box17503_10_gram1082_run24 : Option (Grid 11) := box17503_10_gram1082_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1082_run24_eq : (box17503_10_gram1082_run16.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a2103210a0418041403184a021a0a180431043818041403184a043104381a0414031)) = box17503_10_gram1082_run24 := by decide +kernel

private def box17503_10_gram1082_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1082_run24.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a2103210a0418041403184a021a0a1804310))).map Grid.toRows)
private def box17503_10_gram1082_run32 : Option (Grid 11) := box17503_10_gram1082_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1082_run32_eq : (box17503_10_gram1082_run24.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a2103210a0418041403184a021a0a1804310)) = box17503_10_gram1082_run32 := by decide +kernel

private def box17503_10_gram1082_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1082_run32.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a210))).map Grid.toRows)
private def box17503_10_gram1082_run40 : Option (Grid 11) := box17503_10_gram1082_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1082_run40_eq : (box17503_10_gram1082_run32.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a210)) = box17503_10_gram1082_run40 := by decide +kernel

private def box17503_10_gram1082_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1082_run40.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a04190418041))).map Grid.toRows)
private def box17503_10_gram1082_run48 : Option (Grid 11) := box17503_10_gram1082_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1082_run48_eq : (box17503_10_gram1082_run40.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a04190418041)) = box17503_10_gram1082_run48 := by decide +kernel

private def box17503_10_gram1082_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1082_run48.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a840213043103210))).map Grid.toRows)
private def box17503_10_gram1082_run56 : Option (Grid 11) := box17503_10_gram1082_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1082_run56_eq : (box17503_10_gram1082_run48.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a840213043103210)) = box17503_10_gram1082_run56 := by decide +kernel

private def box17503_10_gram1082_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1082_run56.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a8219893849184908487a381434381a3418431))).map Grid.toRows)
private def box17503_10_gram1082_run64 : Option (Grid 11) := box17503_10_gram1082_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1082_run64_eq : (box17503_10_gram1082_run56.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a8219893849184908487a381434381a3418431)) = box17503_10_gram1082_run64 := by decide +kernel

private def box17503_10_gram1082_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1082_run64.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a82198))).map Grid.toRows)
private def box17503_10_gram1082_run72 : Option (Grid 11) := box17503_10_gram1082_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1082_run72_eq : (box17503_10_gram1082_run64.bind (run row17503Orientation.signs 8 0x607363926092906292312130321070a82198)) = box17503_10_gram1082_run72 := by decide +kernel

private def box17503_10_gram1082_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1082_run72.bind (run row17503Orientation.signs 1 0x6073))).map Grid.toRows)
private def box17503_10_gram1082_run80 : Option (Grid 11) := box17503_10_gram1082_run80Rows.map Grid.ofRows
private theorem box17503_10_gram1082_run80_eq : (box17503_10_gram1082_run72.bind (run row17503Orientation.signs 1 0x6073)) = box17503_10_gram1082_run80 := by decide +kernel

private theorem box17503_10_gram1082_run : box17503_10_gram1080_right.bind (run row17503Orientation.signs 81 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a2103210a0418041403184a021a0a180431043818041403184a043104381a041403184a0a1802130431032104381a041403184a021a0a18043104381a041403184a0a180431040a14381a081a08384a18031) = box17503_10_gram1082_run80 :=
  run_from_eq row17503Orientation.signs 8 73 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a2103210a0418041403184a021a0a180431043818041403184a043104381a041403184a0a1802130431032104381a041403184a021a0a18043104381a041403184a0a180431040a14381a081a08384a18031 box17503_10_gram1082_run0_eq (run_from_eq row17503Orientation.signs 8 65 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a2103210a0418041403184a021a0a180431043818041403184a043104381a041403184a0a1802130431032104381a041403184a021a0a18043104381a041403184a0 box17503_10_gram1082_run8_eq (run_from_eq row17503Orientation.signs 8 57 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a2103210a0418041403184a021a0a180431043818041403184a043104381a041403184a0a1802130431032104381a0414031 box17503_10_gram1082_run16_eq (run_from_eq row17503Orientation.signs 8 49 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a2103210a0418041403184a021a0a180431043818041403184a043104381a0414031 box17503_10_gram1082_run24_eq (run_from_eq row17503Orientation.signs 8 41 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a2103210a0418041403184a021a0a1804310 box17503_10_gram1082_run32_eq (run_from_eq row17503Orientation.signs 8 33 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a210 box17503_10_gram1082_run40_eq (run_from_eq row17503Orientation.signs 8 25 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a04190418041 box17503_10_gram1082_run48_eq (run_from_eq row17503Orientation.signs 8 17 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a840213043103210 box17503_10_gram1082_run56_eq (run_from_eq row17503Orientation.signs 8 9 0x607363926092906292312130321070a8219893849184908487a381434381a3418431 box17503_10_gram1082_run64_eq (run_from_eq row17503Orientation.signs 8 1 0x607363926092906292312130321070a82198 box17503_10_gram1082_run72_eq (box17503_10_gram1082_run80_eq))))))))))

def box17503_10_gram1082 : Tree 11 := .close 81 0x607363926092906292312130321070a8219893849184908487a381434381a3418431923184a021a0a180a84021304310321093849184814382a14381a041904180418431403184a021a0a18021304310a2103210a0418041403184a021a0a180431043818041403184a043104381a041403184a0a1802130431032104381a041403184a021a0a18043104381a041403184a0a180431040a14381a081a08384a18031
private theorem box17503_10_gram1082_checked : box17503_10_gram1082.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1080_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1082_run (by decide +kernel)

def box17503_10_gram1080 : Tree 11 := .split 1 0x84a1 1 8 (53122524400617) box17503_10_gram1081 box17503_10_gram1082
private theorem box17503_10_gram1080_checked : box17503_10_gram1080.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1064_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1080_run box17503_10_gram1080_left_eq box17503_10_gram1080_right_eq box17503_10_gram1081_checked box17503_10_gram1082_checked

def box17503_10_gram1064 : Tree 11 := .split 0 0x0 8 10 (-48642364048421) box17503_10_gram1065 box17503_10_gram1080
theorem box17503_10_gram1064_checked : box17503_10_gram1064.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1063_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1064_run box17503_10_gram1064_left_eq box17503_10_gram1064_right_eq box17503_10_gram1065_checked box17503_10_gram1080_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
