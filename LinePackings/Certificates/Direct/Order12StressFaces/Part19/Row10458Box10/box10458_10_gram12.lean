module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box10.Bounds

/-! # Gram checks for row 10458 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10458_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram0_right.bind (run row10458Orientation.signs 20 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380))).map Grid.toRows)
private def box10458_10_gram12_run0 : Option (Grid 12) := box10458_10_gram12_run0Rows.map Grid.ofRows
private theorem box10458_10_gram12_run0_eq : (box10458_10_gram0_right.bind (run row10458Orientation.signs 20 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380)) = box10458_10_gram12_run0 := by decide +kernel

private theorem box10458_10_gram12_run : box10458_10_gram0_right.bind (run row10458Orientation.signs 20 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380) = box10458_10_gram12_run0 :=
  box10458_10_gram12_run0_eq

private def box10458_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram12_run0 0 0 3 4 (98204838982913) false).map Grid.toRows)
private def box10458_10_gram12_left : Option (Grid 12) := box10458_10_gram12_leftRows.map Grid.ofRows
private theorem box10458_10_gram12_left_eq : splitChild? row10458Orientation.signs box10458_10_gram12_run0 0 0 3 4 (98204838982913) false = box10458_10_gram12_left := by decide +kernel

private def box10458_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram12_run0 0 0 3 4 (98204838982913) true).map Grid.toRows)
private def box10458_10_gram12_right : Option (Grid 12) := box10458_10_gram12_rightRows.map Grid.ofRows
private theorem box10458_10_gram12_right_eq : splitChild? row10458Orientation.signs box10458_10_gram12_run0 0 0 3 4 (98204838982913) true = box10458_10_gram12_right := by decide +kernel

private def box10458_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram12_left.bind (run row10458Orientation.signs 5 0x904140314380a3844031))).map Grid.toRows)
private def box10458_10_gram13_run0 : Option (Grid 12) := box10458_10_gram13_run0Rows.map Grid.ofRows
private theorem box10458_10_gram13_run0_eq : (box10458_10_gram12_left.bind (run row10458Orientation.signs 5 0x904140314380a3844031)) = box10458_10_gram13_run0 := by decide +kernel

private theorem box10458_10_gram13_run : box10458_10_gram12_left.bind (run row10458Orientation.signs 5 0x904140314380a3844031) = box10458_10_gram13_run0 :=
  box10458_10_gram13_run0_eq

private def box10458_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram13_run0 0 0 3 9 (-83593960667366) false).map Grid.toRows)
private def box10458_10_gram13_left : Option (Grid 12) := box10458_10_gram13_leftRows.map Grid.ofRows
private theorem box10458_10_gram13_left_eq : splitChild? row10458Orientation.signs box10458_10_gram13_run0 0 0 3 9 (-83593960667366) false = box10458_10_gram13_left := by decide +kernel

private def box10458_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram13_run0 0 0 3 9 (-83593960667366) true).map Grid.toRows)
private def box10458_10_gram13_right : Option (Grid 12) := box10458_10_gram13_rightRows.map Grid.ofRows
private theorem box10458_10_gram13_right_eq : splitChild? row10458Orientation.signs box10458_10_gram13_run0 0 0 3 9 (-83593960667366) true = box10458_10_gram13_right := by decide +kernel

private theorem box10458_10_gram14_run : box10458_10_gram13_left.bind (run row10458Orientation.signs 0 0x0) = box10458_10_gram13_left :=
  run_from_zero row10458Orientation.signs 0 box10458_10_gram13_left

private def box10458_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram13_left 0 0 3 4 (74642141527486) false).map Grid.toRows)
private def box10458_10_gram14_left : Option (Grid 12) := box10458_10_gram14_leftRows.map Grid.ofRows
private theorem box10458_10_gram14_left_eq : splitChild? row10458Orientation.signs box10458_10_gram13_left 0 0 3 4 (74642141527486) false = box10458_10_gram14_left := by decide +kernel

private def box10458_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram13_left 0 0 3 4 (74642141527486) true).map Grid.toRows)
private def box10458_10_gram14_right : Option (Grid 12) := box10458_10_gram14_rightRows.map Grid.ofRows
private theorem box10458_10_gram14_right_eq : splitChild? row10458Orientation.signs box10458_10_gram13_left 0 0 3 4 (74642141527486) true = box10458_10_gram14_right := by decide +kernel

private def box10458_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram14_left.bind (run row10458Orientation.signs 32 0xb0a4ba94a094907390b2b492b942b04292b1b291b490b4802170b940b0a8b19842b6928690b4a094b984a0847043b052b480438098405074b4a3b2a39073a243b05254328031427032406420b3a8a3974296928693a45074b2a3a24381437043504354324380984032406420b3a8b0a860a8a39782b64296928693a4b084a084b4a3b2a39271a7418031438082704270217098403240a1406420b3a860a8a39782b6b0a642969276a094a084b254718390738743a243814380437043769243804270a740a04380437043a04282419041438042702170873060a8a384a0844083984380437043a041))).map Grid.toRows)
private def box10458_10_gram15_run0 : Option (Grid 12) := box10458_10_gram15_run0Rows.map Grid.ofRows
private theorem box10458_10_gram15_run0_eq : (box10458_10_gram14_left.bind (run row10458Orientation.signs 32 0xb0a4ba94a094907390b2b492b942b04292b1b291b490b4802170b940b0a8b19842b6928690b4a094b984a0847043b052b480438098405074b4a3b2a39073a243b05254328031427032406420b3a8a3974296928693a45074b2a3a24381437043504354324380984032406420b3a8b0a860a8a39782b64296928693a4b084a084b4a3b2a39271a7418031438082704270217098403240a1406420b3a860a8a39782b6b0a642969276a094a084b254718390738743a243814380437043769243804270a740a04380437043a04282419041438042702170873060a8a384a0844083984380437043a041)) = box10458_10_gram15_run0 := by decide +kernel

private def box10458_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram15_run0.bind (run row10458Orientation.signs 32 0xb0a4ba94a094907390b2b492b942b04292b1b291b490b4802170b940b0a8b19842b6928690b4a094b984a0847043b052b480438098405074b4a3b2a39073a243b05254328031427032406420b3a8a3974296928693a45074b2a3a24381437043504354324380984032406420b3a8b0a860a8a39782b64296928693a4b084a084b4a3b2a39271a7418031438082704270217098403240a1406420b3a860a8a39782b6b0a642969276))).map Grid.toRows)
private def box10458_10_gram15_run32 : Option (Grid 12) := box10458_10_gram15_run32Rows.map Grid.ofRows
private theorem box10458_10_gram15_run32_eq : (box10458_10_gram15_run0.bind (run row10458Orientation.signs 32 0xb0a4ba94a094907390b2b492b942b04292b1b291b490b4802170b940b0a8b19842b6928690b4a094b984a0847043b052b480438098405074b4a3b2a39073a243b05254328031427032406420b3a8a3974296928693a45074b2a3a24381437043504354324380984032406420b3a8b0a860a8a39782b64296928693a4b084a084b4a3b2a39271a7418031438082704270217098403240a1406420b3a860a8a39782b6b0a642969276)) = box10458_10_gram15_run32 := by decide +kernel

private def box10458_10_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram15_run32.bind (run row10458Orientation.signs 32 0xb0a4ba94a094907390b2b492b942b04292b1b291b490b4802170b940b0a8b19842b6928690b4a094b984a0847043b052b480438098405074b4a3b2a39073a243b05254328031427032406420b3a8a3974296928693a45074b2a3a243814370435043543243809840))).map Grid.toRows)
private def box10458_10_gram15_run64 : Option (Grid 12) := box10458_10_gram15_run64Rows.map Grid.ofRows
private theorem box10458_10_gram15_run64_eq : (box10458_10_gram15_run32.bind (run row10458Orientation.signs 32 0xb0a4ba94a094907390b2b492b942b04292b1b291b490b4802170b940b0a8b19842b6928690b4a094b984a0847043b052b480438098405074b4a3b2a39073a243b05254328031427032406420b3a8a3974296928693a45074b2a3a243814370435043543243809840)) = box10458_10_gram15_run64 := by decide +kernel

private def box10458_10_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram15_run64.bind (run row10458Orientation.signs 20 0xb0a4ba94a094907390b2b492b942b04292b1b291b490b4802170b940b0a8b19842b6928690b4a094))).map Grid.toRows)
private def box10458_10_gram15_run96 : Option (Grid 12) := box10458_10_gram15_run96Rows.map Grid.ofRows
private theorem box10458_10_gram15_run96_eq : (box10458_10_gram15_run64.bind (run row10458Orientation.signs 20 0xb0a4ba94a094907390b2b492b942b04292b1b291b490b4802170b940b0a8b19842b6928690b4a094)) = box10458_10_gram15_run96 := by decide +kernel

private theorem box10458_10_gram15_run : box10458_10_gram14_left.bind (run row10458Orientation.signs 116 0xb0a4ba94a094907390b2b492b942b04292b1b291b490b4802170b940b0a8b19842b6928690b4a094b984a0847043b052b480438098405074b4a3b2a39073a243b05254328031427032406420b3a8a3974296928693a45074b2a3a24381437043504354324380984032406420b3a8b0a860a8a39782b64296928693a4b084a084b4a3b2a39271a7418031438082704270217098403240a1406420b3a860a8a39782b6b0a642969276a094a084b254718390738743a243814380437043769243804270a740a04380437043a04282419041438042702170873060a8a384a0844083984380437043a041) = box10458_10_gram15_run96 :=
  run_from_eq row10458Orientation.signs 32 84 0xb0a4ba94a094907390b2b492b942b04292b1b291b490b4802170b940b0a8b19842b6928690b4a094b984a0847043b052b480438098405074b4a3b2a39073a243b05254328031427032406420b3a8a3974296928693a45074b2a3a24381437043504354324380984032406420b3a8b0a860a8a39782b64296928693a4b084a084b4a3b2a39271a7418031438082704270217098403240a1406420b3a860a8a39782b6b0a642969276a094a084b254718390738743a243814380437043769243804270a740a04380437043a04282419041438042702170873060a8a384a0844083984380437043a041 box10458_10_gram15_run0_eq (run_from_eq row10458Orientation.signs 32 52 0xb0a4ba94a094907390b2b492b942b04292b1b291b490b4802170b940b0a8b19842b6928690b4a094b984a0847043b052b480438098405074b4a3b2a39073a243b05254328031427032406420b3a8a3974296928693a45074b2a3a24381437043504354324380984032406420b3a8b0a860a8a39782b64296928693a4b084a084b4a3b2a39271a7418031438082704270217098403240a1406420b3a860a8a39782b6b0a642969276 box10458_10_gram15_run32_eq (run_from_eq row10458Orientation.signs 32 20 0xb0a4ba94a094907390b2b492b942b04292b1b291b490b4802170b940b0a8b19842b6928690b4a094b984a0847043b052b480438098405074b4a3b2a39073a243b05254328031427032406420b3a8a3974296928693a45074b2a3a243814370435043543243809840 box10458_10_gram15_run64_eq (box10458_10_gram15_run96_eq)))

def box10458_10_gram15 : Tree 12 := .close 116 0xb0a4ba94a094907390b2b492b942b04292b1b291b490b4802170b940b0a8b19842b6928690b4a094b984a0847043b052b480438098405074b4a3b2a39073a243b05254328031427032406420b3a8a3974296928693a45074b2a3a24381437043504354324380984032406420b3a8b0a860a8a39782b64296928693a4b084a084b4a3b2a39271a7418031438082704270217098403240a1406420b3a860a8a39782b6b0a642969276a094a084b254718390738743a243814380437043769243804270a740a04380437043a04282419041438042702170873060a8a384a0844083984380437043a041
private theorem box10458_10_gram15_checked : box10458_10_gram15.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box10458_10_gram15_run (by decide +kernel)

private def box10458_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram14_right.bind (run row10458Orientation.signs 9 0x824121308743427032708740814370434031))).map Grid.toRows)
private def box10458_10_gram16_run0 : Option (Grid 12) := box10458_10_gram16_run0Rows.map Grid.ofRows
private theorem box10458_10_gram16_run0_eq : (box10458_10_gram14_right.bind (run row10458Orientation.signs 9 0x824121308743427032708740814370434031)) = box10458_10_gram16_run0 := by decide +kernel

private theorem box10458_10_gram16_run : box10458_10_gram14_right.bind (run row10458Orientation.signs 9 0x824121308743427032708740814370434031) = box10458_10_gram16_run0 :=
  box10458_10_gram16_run0_eq

private def box10458_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram16_run0 0 0 3 9 (-104426725544245) false).map Grid.toRows)
private def box10458_10_gram16_left : Option (Grid 12) := box10458_10_gram16_leftRows.map Grid.ofRows
private theorem box10458_10_gram16_left_eq : splitChild? row10458Orientation.signs box10458_10_gram16_run0 0 0 3 9 (-104426725544245) false = box10458_10_gram16_left := by decide +kernel

private def box10458_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram16_run0 0 0 3 9 (-104426725544245) true).map Grid.toRows)
private def box10458_10_gram16_right : Option (Grid 12) := box10458_10_gram16_rightRows.map Grid.ofRows
private theorem box10458_10_gram16_right_eq : splitChild? row10458Orientation.signs box10458_10_gram16_run0 0 0 3 9 (-104426725544245) true = box10458_10_gram16_right := by decide +kernel

private def box10458_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram16_left.bind (run row10458Orientation.signs 14 0xa183b083b3a8a397a741a041a183a397a741a3417183a19887939873))).map Grid.toRows)
private def box10458_10_gram17_run0 : Option (Grid 12) := box10458_10_gram17_run0Rows.map Grid.ofRows
private theorem box10458_10_gram17_run0_eq : (box10458_10_gram16_left.bind (run row10458Orientation.signs 14 0xa183b083b3a8a397a741a041a183a397a741a3417183a19887939873)) = box10458_10_gram17_run0 := by decide +kernel

private theorem box10458_10_gram17_run : box10458_10_gram16_left.bind (run row10458Orientation.signs 14 0xa183b083b3a8a397a741a041a183a397a741a3417183a19887939873) = box10458_10_gram17_run0 :=
  box10458_10_gram17_run0_eq

private def box10458_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram17_run0 0 0 3 4 (86423490255199) false).map Grid.toRows)
private def box10458_10_gram17_left : Option (Grid 12) := box10458_10_gram17_leftRows.map Grid.ofRows
private theorem box10458_10_gram17_left_eq : splitChild? row10458Orientation.signs box10458_10_gram17_run0 0 0 3 4 (86423490255199) false = box10458_10_gram17_left := by decide +kernel

private def box10458_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram17_run0 0 0 3 4 (86423490255199) true).map Grid.toRows)
private def box10458_10_gram17_right : Option (Grid 12) := box10458_10_gram17_rightRows.map Grid.ofRows
private theorem box10458_10_gram17_right_eq : splitChild? row10458Orientation.signs box10458_10_gram17_run0 0 0 3 4 (86423490255199) true = box10458_10_gram17_right := by decide +kernel

private def box10458_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram17_left.bind (run row10458Orientation.signs 24 0x82b6b2a3a24332404296928682b6b2a3a24382708231427032702170b084b4a39873a7438743814380437043a3414031))).map Grid.toRows)
private def box10458_10_gram18_run0 : Option (Grid 12) := box10458_10_gram18_run0Rows.map Grid.ofRows
private theorem box10458_10_gram18_run0_eq : (box10458_10_gram17_left.bind (run row10458Orientation.signs 24 0x82b6b2a3a24332404296928682b6b2a3a24382708231427032702170b084b4a39873a7438743814380437043a3414031)) = box10458_10_gram18_run0 := by decide +kernel

private theorem box10458_10_gram18_run : box10458_10_gram17_left.bind (run row10458Orientation.signs 24 0x82b6b2a3a24332404296928682b6b2a3a24382708231427032702170b084b4a39873a7438743814380437043a3414031) = box10458_10_gram18_run0 :=
  box10458_10_gram18_run0_eq

private def box10458_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram18_run0 0 0 3 9 (-114843107982685) false).map Grid.toRows)
private def box10458_10_gram18_left : Option (Grid 12) := box10458_10_gram18_leftRows.map Grid.ofRows
private theorem box10458_10_gram18_left_eq : splitChild? row10458Orientation.signs box10458_10_gram18_run0 0 0 3 9 (-114843107982685) false = box10458_10_gram18_left := by decide +kernel

private def box10458_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram18_run0 0 0 3 9 (-114843107982685) true).map Grid.toRows)
private def box10458_10_gram18_right : Option (Grid 12) := box10458_10_gram18_rightRows.map Grid.ofRows
private theorem box10458_10_gram18_right_eq : splitChild? row10458Orientation.signs box10458_10_gram18_run0 0 0 3 9 (-114843107982685) true = box10458_10_gram18_right := by decide +kernel

private def box10458_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram18_left.bind (run row10458Orientation.signs 10 0xb06260a8b2989286b9a3a0438270a39787939873))).map Grid.toRows)
private def box10458_10_gram19_run0 : Option (Grid 12) := box10458_10_gram19_run0Rows.map Grid.ofRows
private theorem box10458_10_gram19_run0_eq : (box10458_10_gram18_left.bind (run row10458Orientation.signs 10 0xb06260a8b2989286b9a3a0438270a39787939873)) = box10458_10_gram19_run0 := by decide +kernel

private theorem box10458_10_gram19_run : box10458_10_gram18_left.bind (run row10458Orientation.signs 10 0xb06260a8b2989286b9a3a0438270a39787939873) = box10458_10_gram19_run0 :=
  box10458_10_gram19_run0_eq

private def box10458_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram19_run0 0 0 3 4 (80532815891342) false).map Grid.toRows)
private def box10458_10_gram19_left : Option (Grid 12) := box10458_10_gram19_leftRows.map Grid.ofRows
private theorem box10458_10_gram19_left_eq : splitChild? row10458Orientation.signs box10458_10_gram19_run0 0 0 3 4 (80532815891342) false = box10458_10_gram19_left := by decide +kernel

private def box10458_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram19_run0 0 0 3 4 (80532815891342) true).map Grid.toRows)
private def box10458_10_gram19_right : Option (Grid 12) := box10458_10_gram19_rightRows.map Grid.ofRows
private theorem box10458_10_gram19_right_eq : splitChild? row10458Orientation.signs box10458_10_gram19_run0 0 0 3 4 (80532815891342) true = box10458_10_gram19_right := by decide +kernel

private def box10458_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram19_left.bind (run row10458Orientation.signs 21 0xa0b8a0b4b062b291ba80b4802170b0a860a8b19891a4b9a398738743a1438143a04380437043a3414031))).map Grid.toRows)
private def box10458_10_gram20_run0 : Option (Grid 12) := box10458_10_gram20_run0Rows.map Grid.ofRows
private theorem box10458_10_gram20_run0_eq : (box10458_10_gram19_left.bind (run row10458Orientation.signs 21 0xa0b8a0b4b062b291ba80b4802170b0a860a8b19891a4b9a398738743a1438143a04380437043a3414031)) = box10458_10_gram20_run0 := by decide +kernel

private theorem box10458_10_gram20_run : box10458_10_gram19_left.bind (run row10458Orientation.signs 21 0xa0b8a0b4b062b291ba80b4802170b0a860a8b19891a4b9a398738743a1438143a04380437043a3414031) = box10458_10_gram20_run0 :=
  box10458_10_gram20_run0_eq

def box10458_10_gram20 : Tree 12 := .close 21 0xa0b8a0b4b062b291ba80b4802170b0a860a8b19891a4b9a398738743a1438143a04380437043a3414031
private theorem box10458_10_gram20_checked : box10458_10_gram20.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box10458_10_gram20_run (by decide +kernel)

private def box10458_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram19_right.bind (run row10458Orientation.signs 13 0xb0a4b062b4a0b2a0ba80b480a240a0b8b0a8a0438043a3414031))).map Grid.toRows)
private def box10458_10_gram21_run0 : Option (Grid 12) := box10458_10_gram21_run0Rows.map Grid.ofRows
private theorem box10458_10_gram21_run0_eq : (box10458_10_gram19_right.bind (run row10458Orientation.signs 13 0xb0a4b062b4a0b2a0ba80b480a240a0b8b0a8a0438043a3414031)) = box10458_10_gram21_run0 := by decide +kernel

private theorem box10458_10_gram21_run : box10458_10_gram19_right.bind (run row10458Orientation.signs 13 0xb0a4b062b4a0b2a0ba80b480a240a0b8b0a8a0438043a3414031) = box10458_10_gram21_run0 :=
  box10458_10_gram21_run0_eq

def box10458_10_gram21 : Tree 12 := .close 13 0xb0a4b062b4a0b2a0ba80b480a240a0b8b0a8a0438043a3414031
private theorem box10458_10_gram21_checked : box10458_10_gram21.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box10458_10_gram21_run (by decide +kernel)

def box10458_10_gram19 : Tree 12 := .split 10 0xb06260a8b2989286b9a3a0438270a39787939873 3 4 (80532815891342) box10458_10_gram20 box10458_10_gram21
private theorem box10458_10_gram19_checked : box10458_10_gram19.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box10458_10_gram19_run box10458_10_gram19_left_eq box10458_10_gram19_right_eq box10458_10_gram20_checked box10458_10_gram21_checked

private def box10458_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram18_right.bind (run row10458Orientation.signs 19 0xb062b2a3a24332909286827042707093903160a891a4a143a043b3a8a397a793879398739073))).map Grid.toRows)
private def box10458_10_gram22_run0 : Option (Grid 12) := box10458_10_gram22_run0Rows.map Grid.ofRows
private theorem box10458_10_gram22_run0_eq : (box10458_10_gram18_right.bind (run row10458Orientation.signs 19 0xb062b2a3a24332909286827042707093903160a891a4a143a043b3a8a397a793879398739073)) = box10458_10_gram22_run0 := by decide +kernel

private theorem box10458_10_gram22_run : box10458_10_gram18_right.bind (run row10458Orientation.signs 19 0xb062b2a3a24332909286827042707093903160a891a4a143a043b3a8a397a793879398739073) = box10458_10_gram22_run0 :=
  box10458_10_gram22_run0_eq

private def box10458_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram22_run0 0 0 3 4 (80532815891342) false).map Grid.toRows)
private def box10458_10_gram22_left : Option (Grid 12) := box10458_10_gram22_leftRows.map Grid.ofRows
private theorem box10458_10_gram22_left_eq : splitChild? row10458Orientation.signs box10458_10_gram22_run0 0 0 3 4 (80532815891342) false = box10458_10_gram22_left := by decide +kernel

private def box10458_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram22_run0 0 0 3 4 (80532815891342) true).map Grid.toRows)
private def box10458_10_gram22_right : Option (Grid 12) := box10458_10_gram22_rightRows.map Grid.ofRows
private theorem box10458_10_gram22_right_eq : splitChild? row10458Orientation.signs box10458_10_gram22_run0 0 0 3 4 (80532815891342) true = box10458_10_gram22_right := by decide +kernel

private def box10458_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram22_left.bind (run row10458Orientation.signs 6 0x43b0b480b3a8b0a8a3948043))).map Grid.toRows)
private def box10458_10_gram23_run0 : Option (Grid 12) := box10458_10_gram23_run0Rows.map Grid.ofRows
private theorem box10458_10_gram23_run0_eq : (box10458_10_gram22_left.bind (run row10458Orientation.signs 6 0x43b0b480b3a8b0a8a3948043)) = box10458_10_gram23_run0 := by decide +kernel

private theorem box10458_10_gram23_run : box10458_10_gram22_left.bind (run row10458Orientation.signs 6 0x43b0b480b3a8b0a8a3948043) = box10458_10_gram23_run0 :=
  box10458_10_gram23_run0_eq

def box10458_10_gram23 : Tree 12 := .close 6 0x43b0b480b3a8b0a8a3948043
private theorem box10458_10_gram23_checked : box10458_10_gram23.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box10458_10_gram23_run (by decide +kernel)

private def box10458_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram22_right.bind (run row10458Orientation.signs 9 0xa0b4b0a4b480a0b8b0a8a0438043a3414031))).map Grid.toRows)
private def box10458_10_gram24_run0 : Option (Grid 12) := box10458_10_gram24_run0Rows.map Grid.ofRows
private theorem box10458_10_gram24_run0_eq : (box10458_10_gram22_right.bind (run row10458Orientation.signs 9 0xa0b4b0a4b480a0b8b0a8a0438043a3414031)) = box10458_10_gram24_run0 := by decide +kernel

private theorem box10458_10_gram24_run : box10458_10_gram22_right.bind (run row10458Orientation.signs 9 0xa0b4b0a4b480a0b8b0a8a0438043a3414031) = box10458_10_gram24_run0 :=
  box10458_10_gram24_run0_eq

def box10458_10_gram24 : Tree 12 := .close 9 0xa0b4b0a4b480a0b8b0a8a0438043a3414031
private theorem box10458_10_gram24_checked : box10458_10_gram24.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box10458_10_gram24_run (by decide +kernel)

def box10458_10_gram22 : Tree 12 := .split 19 0xb062b2a3a24332909286827042707093903160a891a4a143a043b3a8a397a793879398739073 3 4 (80532815891342) box10458_10_gram23 box10458_10_gram24
private theorem box10458_10_gram22_checked : box10458_10_gram22.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box10458_10_gram22_run box10458_10_gram22_left_eq box10458_10_gram22_right_eq box10458_10_gram23_checked box10458_10_gram24_checked

def box10458_10_gram18 : Tree 12 := .split 24 0x82b6b2a3a24332404296928682b6b2a3a24382708231427032702170b084b4a39873a7438743814380437043a3414031 3 9 (-114843107982685) box10458_10_gram19 box10458_10_gram22
private theorem box10458_10_gram18_checked : box10458_10_gram18.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box10458_10_gram18_run box10458_10_gram18_left_eq box10458_10_gram18_right_eq box10458_10_gram19_checked box10458_10_gram22_checked

private def box10458_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram17_right.bind (run row10458Orientation.signs 15 0x54a0a043a397b184b084b4a3a783b08387438143804370435043a3414031))).map Grid.toRows)
private def box10458_10_gram25_run0 : Option (Grid 12) := box10458_10_gram25_run0Rows.map Grid.ofRows
private theorem box10458_10_gram25_run0_eq : (box10458_10_gram17_right.bind (run row10458Orientation.signs 15 0x54a0a043a397b184b084b4a3a783b08387438143804370435043a3414031)) = box10458_10_gram25_run0 := by decide +kernel

private theorem box10458_10_gram25_run : box10458_10_gram17_right.bind (run row10458Orientation.signs 15 0x54a0a043a397b184b084b4a3a783b08387438143804370435043a3414031) = box10458_10_gram25_run0 :=
  box10458_10_gram25_run0_eq

private def box10458_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram25_run0 0 0 3 9 (-114843107982685) false).map Grid.toRows)
private def box10458_10_gram25_left : Option (Grid 12) := box10458_10_gram25_leftRows.map Grid.ofRows
private theorem box10458_10_gram25_left_eq : splitChild? row10458Orientation.signs box10458_10_gram25_run0 0 0 3 9 (-114843107982685) false = box10458_10_gram25_left := by decide +kernel

private def box10458_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram25_run0 0 0 3 9 (-114843107982685) true).map Grid.toRows)
private def box10458_10_gram25_right : Option (Grid 12) := box10458_10_gram25_rightRows.map Grid.ofRows
private theorem box10458_10_gram25_right_eq : splitChild? row10458Orientation.signs box10458_10_gram25_run0 0 0 3 9 (-114843107982685) true = box10458_10_gram25_right := by decide +kernel

private def box10458_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram25_left.bind (run row10458Orientation.signs 32 0xb084b052b4a0b2a0b480a240a0b8507454a37093b052b27142312130b0a8b19891a490a453745074b9a354a37183a143a04354a03290a3975397a794a394a09495748793749398439043))).map Grid.toRows)
private def box10458_10_gram26_run0 : Option (Grid 12) := box10458_10_gram26_run0Rows.map Grid.ofRows
private theorem box10458_10_gram26_run0_eq : (box10458_10_gram25_left.bind (run row10458Orientation.signs 32 0xb084b052b4a0b2a0b480a240a0b8507454a37093b052b27142312130b0a8b19891a490a453745074b9a354a37183a143a04354a03290a3975397a794a394a09495748793749398439043)) = box10458_10_gram26_run0 := by decide +kernel

private def box10458_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram26_run0.bind (run row10458Orientation.signs 5 0xb084b052b4a0b2a0b480))).map Grid.toRows)
private def box10458_10_gram26_run32 : Option (Grid 12) := box10458_10_gram26_run32Rows.map Grid.ofRows
private theorem box10458_10_gram26_run32_eq : (box10458_10_gram26_run0.bind (run row10458Orientation.signs 5 0xb084b052b4a0b2a0b480)) = box10458_10_gram26_run32 := by decide +kernel

private theorem box10458_10_gram26_run : box10458_10_gram25_left.bind (run row10458Orientation.signs 37 0xb084b052b4a0b2a0b480a240a0b8507454a37093b052b27142312130b0a8b19891a490a453745074b9a354a37183a143a04354a03290a3975397a794a394a09495748793749398439043) = box10458_10_gram26_run32 :=
  run_from_eq row10458Orientation.signs 32 5 0xb084b052b4a0b2a0b480a240a0b8507454a37093b052b27142312130b0a8b19891a490a453745074b9a354a37183a143a04354a03290a3975397a794a394a09495748793749398439043 box10458_10_gram26_run0_eq (box10458_10_gram26_run32_eq)

def box10458_10_gram26 : Tree 12 := .close 37 0xb084b052b4a0b2a0b480a240a0b8507454a37093b052b27142312130b0a8b19891a490a453745074b9a354a37183a143a04354a03290a3975397a794a394a09495748793749398439043
private theorem box10458_10_gram26_checked : box10458_10_gram26.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box10458_10_gram26_run (by decide +kernel)

private def box10458_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram25_right.bind (run row10458Orientation.signs 15 0x3290b79160a8b19891a490a4b9a37183a143a043b3a8a397a79387939873))).map Grid.toRows)
private def box10458_10_gram27_run0 : Option (Grid 12) := box10458_10_gram27_run0Rows.map Grid.ofRows
private theorem box10458_10_gram27_run0_eq : (box10458_10_gram25_right.bind (run row10458Orientation.signs 15 0x3290b79160a8b19891a490a4b9a37183a143a043b3a8a397a79387939873)) = box10458_10_gram27_run0 := by decide +kernel

private theorem box10458_10_gram27_run : box10458_10_gram25_right.bind (run row10458Orientation.signs 15 0x3290b79160a8b19891a490a4b9a37183a143a043b3a8a397a79387939873) = box10458_10_gram27_run0 :=
  box10458_10_gram27_run0_eq

private def box10458_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram27_run0 0 0 3 4 (92314164619056) false).map Grid.toRows)
private def box10458_10_gram27_left : Option (Grid 12) := box10458_10_gram27_leftRows.map Grid.ofRows
private theorem box10458_10_gram27_left_eq : splitChild? row10458Orientation.signs box10458_10_gram27_run0 0 0 3 4 (92314164619056) false = box10458_10_gram27_left := by decide +kernel

private def box10458_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram27_run0 0 0 3 4 (92314164619056) true).map Grid.toRows)
private def box10458_10_gram27_right : Option (Grid 12) := box10458_10_gram27_rightRows.map Grid.ofRows
private theorem box10458_10_gram27_right_eq : splitChild? row10458Orientation.signs box10458_10_gram27_run0 0 0 3 4 (92314164619056) true = box10458_10_gram27_right := by decide +kernel

private def box10458_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram27_left.bind (run row10458Orientation.signs 22 0xb084b062b4a0b2a0b480a240a0b8b062b27142702170b0a8b1987183987387438143a04380437043a3414031))).map Grid.toRows)
private def box10458_10_gram28_run0 : Option (Grid 12) := box10458_10_gram28_run0Rows.map Grid.ofRows
private theorem box10458_10_gram28_run0_eq : (box10458_10_gram27_left.bind (run row10458Orientation.signs 22 0xb084b062b4a0b2a0b480a240a0b8b062b27142702170b0a8b1987183987387438143a04380437043a3414031)) = box10458_10_gram28_run0 := by decide +kernel

private theorem box10458_10_gram28_run : box10458_10_gram27_left.bind (run row10458Orientation.signs 22 0xb084b062b4a0b2a0b480a240a0b8b062b27142702170b0a8b1987183987387438143a04380437043a3414031) = box10458_10_gram28_run0 :=
  box10458_10_gram28_run0_eq

def box10458_10_gram28 : Tree 12 := .close 22 0xb084b062b4a0b2a0b480a240a0b8b062b27142702170b0a8b1987183987387438143a04380437043a3414031
private theorem box10458_10_gram28_checked : box10458_10_gram28.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box10458_10_gram28_run (by decide +kernel)

private def box10458_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram27_right.bind (run row10458Orientation.signs 21 0xba80a840a0b8b0a8b062b271a840a0b8b0a8b1987183984387438143a0438043b062b271a34140312130))).map Grid.toRows)
private def box10458_10_gram29_run0 : Option (Grid 12) := box10458_10_gram29_run0Rows.map Grid.ofRows
private theorem box10458_10_gram29_run0_eq : (box10458_10_gram27_right.bind (run row10458Orientation.signs 21 0xba80a840a0b8b0a8b062b271a840a0b8b0a8b1987183984387438143a0438043b062b271a34140312130)) = box10458_10_gram29_run0 := by decide +kernel

private theorem box10458_10_gram29_run : box10458_10_gram27_right.bind (run row10458Orientation.signs 21 0xba80a840a0b8b0a8b062b271a840a0b8b0a8b1987183984387438143a0438043b062b271a34140312130) = box10458_10_gram29_run0 :=
  box10458_10_gram29_run0_eq

def box10458_10_gram29 : Tree 12 := .close 21 0xba80a840a0b8b0a8b062b271a840a0b8b0a8b1987183984387438143a0438043b062b271a34140312130
private theorem box10458_10_gram29_checked : box10458_10_gram29.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box10458_10_gram29_run (by decide +kernel)

def box10458_10_gram27 : Tree 12 := .split 15 0x3290b79160a8b19891a490a4b9a37183a143a043b3a8a397a79387939873 3 4 (92314164619056) box10458_10_gram28 box10458_10_gram29
private theorem box10458_10_gram27_checked : box10458_10_gram27.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box10458_10_gram27_run box10458_10_gram27_left_eq box10458_10_gram27_right_eq box10458_10_gram28_checked box10458_10_gram29_checked

def box10458_10_gram25 : Tree 12 := .split 15 0x54a0a043a397b184b084b4a3a783b08387438143804370435043a3414031 3 9 (-114843107982685) box10458_10_gram26 box10458_10_gram27
private theorem box10458_10_gram25_checked : box10458_10_gram25.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box10458_10_gram25_run box10458_10_gram25_left_eq box10458_10_gram25_right_eq box10458_10_gram26_checked box10458_10_gram27_checked

def box10458_10_gram17 : Tree 12 := .split 14 0xa183b083b3a8a397a741a041a183a397a741a3417183a19887939873 3 4 (86423490255199) box10458_10_gram18 box10458_10_gram25
private theorem box10458_10_gram17_checked : box10458_10_gram17.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box10458_10_gram17_run box10458_10_gram17_left_eq box10458_10_gram17_right_eq box10458_10_gram18_checked box10458_10_gram25_checked

private def box10458_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram16_right.bind (run row10458Orientation.signs 25 0xb0a6a183a043b3a860a8a397a741a183a043a341a397a197a740a09871838273a0413290a198a09487937093987390739031))).map Grid.toRows)
private def box10458_10_gram30_run0 : Option (Grid 12) := box10458_10_gram30_run0Rows.map Grid.ofRows
private theorem box10458_10_gram30_run0_eq : (box10458_10_gram16_right.bind (run row10458Orientation.signs 25 0xb0a6a183a043b3a860a8a397a741a183a043a341a397a197a740a09871838273a0413290a198a09487937093987390739031)) = box10458_10_gram30_run0 := by decide +kernel

private theorem box10458_10_gram30_run : box10458_10_gram16_right.bind (run row10458Orientation.signs 25 0xb0a6a183a043b3a860a8a397a741a183a043a341a397a197a740a09871838273a0413290a198a09487937093987390739031) = box10458_10_gram30_run0 :=
  box10458_10_gram30_run0_eq

private def box10458_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram30_run0 0 0 3 4 (86423490255199) false).map Grid.toRows)
private def box10458_10_gram30_left : Option (Grid 12) := box10458_10_gram30_leftRows.map Grid.ofRows
private theorem box10458_10_gram30_left_eq : splitChild? row10458Orientation.signs box10458_10_gram30_run0 0 0 3 4 (86423490255199) false = box10458_10_gram30_left := by decide +kernel

private def box10458_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram30_run0 0 0 3 4 (86423490255199) true).map Grid.toRows)
private def box10458_10_gram30_right : Option (Grid 12) := box10458_10_gram30_rightRows.map Grid.ofRows
private theorem box10458_10_gram30_right_eq : splitChild? row10458Orientation.signs box10458_10_gram30_run0 0 0 3 4 (86423490255199) true = box10458_10_gram30_right := by decide +kernel

private def box10458_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram30_left.bind (run row10458Orientation.signs 2 0xa394a341))).map Grid.toRows)
private def box10458_10_gram31_run0 : Option (Grid 12) := box10458_10_gram31_run0Rows.map Grid.ofRows
private theorem box10458_10_gram31_run0_eq : (box10458_10_gram30_left.bind (run row10458Orientation.signs 2 0xa394a341)) = box10458_10_gram31_run0 := by decide +kernel

private theorem box10458_10_gram31_run : box10458_10_gram30_left.bind (run row10458Orientation.signs 2 0xa394a341) = box10458_10_gram31_run0 :=
  box10458_10_gram31_run0_eq

def box10458_10_gram31 : Tree 12 := .close 2 0xa394a341
private theorem box10458_10_gram31_checked : box10458_10_gram31.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box10458_10_gram31_run (by decide +kernel)

private def box10458_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram30_right.bind (run row10458Orientation.signs 10 0xb084b4a3a78390738743814380437043a3414031))).map Grid.toRows)
private def box10458_10_gram32_run0 : Option (Grid 12) := box10458_10_gram32_run0Rows.map Grid.ofRows
private theorem box10458_10_gram32_run0_eq : (box10458_10_gram30_right.bind (run row10458Orientation.signs 10 0xb084b4a3a78390738743814380437043a3414031)) = box10458_10_gram32_run0 := by decide +kernel

private theorem box10458_10_gram32_run : box10458_10_gram30_right.bind (run row10458Orientation.signs 10 0xb084b4a3a78390738743814380437043a3414031) = box10458_10_gram32_run0 :=
  box10458_10_gram32_run0_eq

private def box10458_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram32_run0 0 0 3 9 (-94010343105806) false).map Grid.toRows)
private def box10458_10_gram32_left : Option (Grid 12) := box10458_10_gram32_leftRows.map Grid.ofRows
private theorem box10458_10_gram32_left_eq : splitChild? row10458Orientation.signs box10458_10_gram32_run0 0 0 3 9 (-94010343105806) false = box10458_10_gram32_left := by decide +kernel

private def box10458_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram32_run0 0 0 3 9 (-94010343105806) true).map Grid.toRows)
private def box10458_10_gram32_right : Option (Grid 12) := box10458_10_gram32_rightRows.map Grid.ofRows
private theorem box10458_10_gram32_right_eq : splitChild? row10458Orientation.signs box10458_10_gram32_run0 0 0 3 9 (-94010343105806) true = box10458_10_gram32_right := by decide +kernel

private def box10458_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram32_left.bind (run row10458Orientation.signs 23 0xb062b2a3a243423121303290928682719031213060a882b691a4b2a37183a143a0433290b3a8a397879398739031))).map Grid.toRows)
private def box10458_10_gram33_run0 : Option (Grid 12) := box10458_10_gram33_run0Rows.map Grid.ofRows
private theorem box10458_10_gram33_run0_eq : (box10458_10_gram32_left.bind (run row10458Orientation.signs 23 0xb062b2a3a243423121303290928682719031213060a882b691a4b2a37183a143a0433290b3a8a397879398739031)) = box10458_10_gram33_run0 := by decide +kernel

private theorem box10458_10_gram33_run : box10458_10_gram32_left.bind (run row10458Orientation.signs 23 0xb062b2a3a243423121303290928682719031213060a882b691a4b2a37183a143a0433290b3a8a397879398739031) = box10458_10_gram33_run0 :=
  box10458_10_gram33_run0_eq

private def box10458_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram33_run0 0 0 3 4 (92314164619056) false).map Grid.toRows)
private def box10458_10_gram33_left : Option (Grid 12) := box10458_10_gram33_leftRows.map Grid.ofRows
private theorem box10458_10_gram33_left_eq : splitChild? row10458Orientation.signs box10458_10_gram33_run0 0 0 3 4 (92314164619056) false = box10458_10_gram33_left := by decide +kernel

private def box10458_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram33_run0 0 0 3 4 (92314164619056) true).map Grid.toRows)
private def box10458_10_gram33_right : Option (Grid 12) := box10458_10_gram33_rightRows.map Grid.ofRows
private theorem box10458_10_gram33_right_eq : splitChild? row10458Orientation.signs box10458_10_gram33_run0 0 0 3 4 (92314164619056) true = box10458_10_gram33_right := by decide +kernel

private def box10458_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram33_left.bind (run row10458Orientation.signs 5 0xa430a0b8b0a8a3948043))).map Grid.toRows)
private def box10458_10_gram34_run0 : Option (Grid 12) := box10458_10_gram34_run0Rows.map Grid.ofRows
private theorem box10458_10_gram34_run0_eq : (box10458_10_gram33_left.bind (run row10458Orientation.signs 5 0xa430a0b8b0a8a3948043)) = box10458_10_gram34_run0 := by decide +kernel

private theorem box10458_10_gram34_run : box10458_10_gram33_left.bind (run row10458Orientation.signs 5 0xa430a0b8b0a8a3948043) = box10458_10_gram34_run0 :=
  box10458_10_gram34_run0_eq

def box10458_10_gram34 : Tree 12 := .close 5 0xa430a0b8b0a8a3948043
private theorem box10458_10_gram34_checked : box10458_10_gram34.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box10458_10_gram34_run (by decide +kernel)

private def box10458_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram33_right.bind (run row10458Orientation.signs 16 0xa042a2b042b0b4a0b2a0ba80b480a840a240a0b8b0a8a0438043a34142314031))).map Grid.toRows)
private def box10458_10_gram35_run0 : Option (Grid 12) := box10458_10_gram35_run0Rows.map Grid.ofRows
private theorem box10458_10_gram35_run0_eq : (box10458_10_gram33_right.bind (run row10458Orientation.signs 16 0xa042a2b042b0b4a0b2a0ba80b480a840a240a0b8b0a8a0438043a34142314031)) = box10458_10_gram35_run0 := by decide +kernel

private theorem box10458_10_gram35_run : box10458_10_gram33_right.bind (run row10458Orientation.signs 16 0xa042a2b042b0b4a0b2a0ba80b480a840a240a0b8b0a8a0438043a34142314031) = box10458_10_gram35_run0 :=
  box10458_10_gram35_run0_eq

def box10458_10_gram35 : Tree 12 := .close 16 0xa042a2b042b0b4a0b2a0ba80b480a840a240a0b8b0a8a0438043a34142314031
private theorem box10458_10_gram35_checked : box10458_10_gram35.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box10458_10_gram35_run (by decide +kernel)

def box10458_10_gram33 : Tree 12 := .split 23 0xb062b2a3a243423121303290928682719031213060a882b691a4b2a37183a143a0433290b3a8a397879398739031 3 4 (92314164619056) box10458_10_gram34 box10458_10_gram35
private theorem box10458_10_gram33_checked : box10458_10_gram33.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box10458_10_gram33_run box10458_10_gram33_left_eq box10458_10_gram33_right_eq box10458_10_gram34_checked box10458_10_gram35_checked

private def box10458_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram32_right.bind (run row10458Orientation.signs 4 0x3094907390439031))).map Grid.toRows)
private def box10458_10_gram36_run0 : Option (Grid 12) := box10458_10_gram36_run0Rows.map Grid.ofRows
private theorem box10458_10_gram36_run0_eq : (box10458_10_gram32_right.bind (run row10458Orientation.signs 4 0x3094907390439031)) = box10458_10_gram36_run0 := by decide +kernel

private theorem box10458_10_gram36_run : box10458_10_gram32_right.bind (run row10458Orientation.signs 4 0x3094907390439031) = box10458_10_gram36_run0 :=
  box10458_10_gram36_run0_eq

def box10458_10_gram36 : Tree 12 := .close 4 0x3094907390439031
private theorem box10458_10_gram36_checked : box10458_10_gram36.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box10458_10_gram36_run (by decide +kernel)

def box10458_10_gram32 : Tree 12 := .split 10 0xb084b4a3a78390738743814380437043a3414031 3 9 (-94010343105806) box10458_10_gram33 box10458_10_gram36
private theorem box10458_10_gram32_checked : box10458_10_gram32.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box10458_10_gram32_run box10458_10_gram32_left_eq box10458_10_gram32_right_eq box10458_10_gram33_checked box10458_10_gram36_checked

def box10458_10_gram30 : Tree 12 := .split 25 0xb0a6a183a043b3a860a8a397a741a183a043a341a397a197a740a09871838273a0413290a198a09487937093987390739031 3 4 (86423490255199) box10458_10_gram31 box10458_10_gram32
private theorem box10458_10_gram30_checked : box10458_10_gram30.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box10458_10_gram30_run box10458_10_gram30_left_eq box10458_10_gram30_right_eq box10458_10_gram31_checked box10458_10_gram32_checked

def box10458_10_gram16 : Tree 12 := .split 9 0x824121308743427032708740814370434031 3 9 (-104426725544245) box10458_10_gram17 box10458_10_gram30
private theorem box10458_10_gram16_checked : box10458_10_gram16.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box10458_10_gram16_run box10458_10_gram16_left_eq box10458_10_gram16_right_eq box10458_10_gram17_checked box10458_10_gram30_checked

def box10458_10_gram14 : Tree 12 := .split 0 0x0 3 4 (74642141527486) box10458_10_gram15 box10458_10_gram16
private theorem box10458_10_gram14_checked : box10458_10_gram14.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box10458_10_gram14_run box10458_10_gram14_left_eq box10458_10_gram14_right_eq box10458_10_gram15_checked box10458_10_gram16_checked

private def box10458_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram13_right.bind (run row10458Orientation.signs 32 0x9263924363924392937242914271923163903290913071302130321063a8a39742962193927360929372643242719231903163903290a740213042103210a097a0942193709392739372923190313290913071302130321021937093927390737043a79293727032213032979031))).map Grid.toRows)
private def box10458_10_gram37_run0 : Option (Grid 12) := box10458_10_gram37_run0Rows.map Grid.ofRows
private theorem box10458_10_gram37_run0_eq : (box10458_10_gram13_right.bind (run row10458Orientation.signs 32 0x9263924363924392937242914271923163903290913071302130321063a8a39742962193927360929372643242719231903163903290a740213042103210a097a0942193709392739372923190313290913071302130321021937093927390737043a79293727032213032979031)) = box10458_10_gram37_run0 := by decide +kernel

private def box10458_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram37_run0.bind (run row10458Orientation.signs 23 0x9263924363924392937242914271923163903290913071302130321063a8a3974296219392736092937264324271))).map Grid.toRows)
private def box10458_10_gram37_run32 : Option (Grid 12) := box10458_10_gram37_run32Rows.map Grid.ofRows
private theorem box10458_10_gram37_run32_eq : (box10458_10_gram37_run0.bind (run row10458Orientation.signs 23 0x9263924363924392937242914271923163903290913071302130321063a8a3974296219392736092937264324271)) = box10458_10_gram37_run32 := by decide +kernel

private theorem box10458_10_gram37_run : box10458_10_gram13_right.bind (run row10458Orientation.signs 55 0x9263924363924392937242914271923163903290913071302130321063a8a39742962193927360929372643242719231903163903290a740213042103210a097a0942193709392739372923190313290913071302130321021937093927390737043a79293727032213032979031) = box10458_10_gram37_run32 :=
  run_from_eq row10458Orientation.signs 32 23 0x9263924363924392937242914271923163903290913071302130321063a8a39742962193927360929372643242719231903163903290a740213042103210a097a0942193709392739372923190313290913071302130321021937093927390737043a79293727032213032979031 box10458_10_gram37_run0_eq (box10458_10_gram37_run32_eq)

def box10458_10_gram37 : Tree 12 := .close 55 0x9263924363924392937242914271923163903290913071302130321063a8a39742962193927360929372643242719231903163903290a740213042103210a097a0942193709392739372923190313290913071302130321021937093927390737043a79293727032213032979031
private theorem box10458_10_gram37_checked : box10458_10_gram37.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box10458_10_gram37_run (by decide +kernel)

def box10458_10_gram13 : Tree 12 := .split 5 0x904140314380a3844031 3 9 (-83593960667366) box10458_10_gram14 box10458_10_gram37
private theorem box10458_10_gram13_checked : box10458_10_gram13.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box10458_10_gram13_run box10458_10_gram13_left_eq box10458_10_gram13_right_eq box10458_10_gram14_checked box10458_10_gram37_checked

private def box10458_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram12_right.bind (run row10458Orientation.signs 32 0xa19771838743a0438043a341a04142314031324021304310a197b0a6a7414231403132402130431060a8718387438143a043a341a04142314031324021304310a197a7418231423140313240823021304310a198987471838743814380434231403132402130431042314031327087402130431070437032403132704310704340314310))).map Grid.toRows)
private def box10458_10_gram38_run0 : Option (Grid 12) := box10458_10_gram38_run0Rows.map Grid.ofRows
private theorem box10458_10_gram38_run0_eq : (box10458_10_gram12_right.bind (run row10458Orientation.signs 32 0xa19771838743a0438043a341a04142314031324021304310a197b0a6a7414231403132402130431060a8718387438143a043a341a04142314031324021304310a197a7418231423140313240823021304310a198987471838743814380434231403132402130431042314031327087402130431070437032403132704310704340314310)) = box10458_10_gram38_run0 := by decide +kernel

private def box10458_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram38_run0.bind (run row10458Orientation.signs 32 0xa19771838743a0438043a341a04142314031324021304310a197b0a6a7414231403132402130431060a8718387438143a043a341a04142314031324021304310a197a741))).map Grid.toRows)
private def box10458_10_gram38_run32 : Option (Grid 12) := box10458_10_gram38_run32Rows.map Grid.ofRows
private theorem box10458_10_gram38_run32_eq : (box10458_10_gram38_run0.bind (run row10458Orientation.signs 32 0xa19771838743a0438043a341a04142314031324021304310a197b0a6a7414231403132402130431060a8718387438143a043a341a04142314031324021304310a197a741)) = box10458_10_gram38_run32 := by decide +kernel

private def box10458_10_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram38_run32.bind (run row10458Orientation.signs 2 0xa1977183))).map Grid.toRows)
private def box10458_10_gram38_run64 : Option (Grid 12) := box10458_10_gram38_run64Rows.map Grid.ofRows
private theorem box10458_10_gram38_run64_eq : (box10458_10_gram38_run32.bind (run row10458Orientation.signs 2 0xa1977183)) = box10458_10_gram38_run64 := by decide +kernel

private theorem box10458_10_gram38_run : box10458_10_gram12_right.bind (run row10458Orientation.signs 66 0xa19771838743a0438043a341a04142314031324021304310a197b0a6a7414231403132402130431060a8718387438143a043a341a04142314031324021304310a197a7418231423140313240823021304310a198987471838743814380434231403132402130431042314031327087402130431070437032403132704310704340314310) = box10458_10_gram38_run64 :=
  run_from_eq row10458Orientation.signs 32 34 0xa19771838743a0438043a341a04142314031324021304310a197b0a6a7414231403132402130431060a8718387438143a043a341a04142314031324021304310a197a7418231423140313240823021304310a198987471838743814380434231403132402130431042314031327087402130431070437032403132704310704340314310 box10458_10_gram38_run0_eq (run_from_eq row10458Orientation.signs 32 2 0xa19771838743a0438043a341a04142314031324021304310a197b0a6a7414231403132402130431060a8718387438143a043a341a04142314031324021304310a197a741 box10458_10_gram38_run32_eq (box10458_10_gram38_run64_eq))

private def box10458_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram38_run64 0 0 3 9 (-83593960667366) false).map Grid.toRows)
private def box10458_10_gram38_left : Option (Grid 12) := box10458_10_gram38_leftRows.map Grid.ofRows
private theorem box10458_10_gram38_left_eq : splitChild? row10458Orientation.signs box10458_10_gram38_run64 0 0 3 9 (-83593960667366) false = box10458_10_gram38_left := by decide +kernel

private def box10458_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram38_run64 0 0 3 9 (-83593960667366) true).map Grid.toRows)
private def box10458_10_gram38_right : Option (Grid 12) := box10458_10_gram38_rightRows.map Grid.ofRows
private theorem box10458_10_gram38_right_eq : splitChild? row10458Orientation.signs box10458_10_gram38_run64 0 0 3 9 (-83593960667366) true = box10458_10_gram38_right := by decide +kernel

private def box10458_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram38_left.bind (run row10458Orientation.signs 32 0x82b682a6a2b5b294b97442a3a243b7428271a2b042b086a0b4a0b2a042a0ba80b480a840a340a2403240213086baa0b8b0a842969286b0624231a84032402130a0b882b642969286b2a3a243b06242313240213082b642969286b2a3a24342313240213086bab3a8b0a882b642969286b2a3718398738743a243814380434231a84032402130431086bab3a882b642969286b2a398738743a243a04380438271a341423140313290a8402130431086bab3a882b690a4b2a3a243a0438043a34142314031a84032402130431086bab3a8a397a0438043a341a04142314031a840324021304310))).map Grid.toRows)
private def box10458_10_gram39_run0 : Option (Grid 12) := box10458_10_gram39_run0Rows.map Grid.ofRows
private theorem box10458_10_gram39_run0_eq : (box10458_10_gram38_left.bind (run row10458Orientation.signs 32 0x82b682a6a2b5b294b97442a3a243b7428271a2b042b086a0b4a0b2a042a0ba80b480a840a340a2403240213086baa0b8b0a842969286b0624231a84032402130a0b882b642969286b2a3a243b06242313240213082b642969286b2a3a24342313240213086bab3a8b0a882b642969286b2a3718398738743a243814380434231a84032402130431086bab3a882b642969286b2a398738743a243a04380438271a341423140313290a8402130431086bab3a882b690a4b2a3a243a0438043a34142314031a84032402130431086bab3a8a397a0438043a341a04142314031a840324021304310)) = box10458_10_gram39_run0 := by decide +kernel

private def box10458_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram39_run0.bind (run row10458Orientation.signs 32 0x82b682a6a2b5b294b97442a3a243b7428271a2b042b086a0b4a0b2a042a0ba80b480a840a340a2403240213086baa0b8b0a842969286b0624231a84032402130a0b882b642969286b2a3a243b06242313240213082b642969286b2a3a24342313240213086bab3a8b0a882b642969286b2a3718398738743a243814380434231a84032402130431086bab3a882b642969286b2a398738743a243a04380438271a34142314031))).map Grid.toRows)
private def box10458_10_gram39_run32 : Option (Grid 12) := box10458_10_gram39_run32Rows.map Grid.ofRows
private theorem box10458_10_gram39_run32_eq : (box10458_10_gram39_run0.bind (run row10458Orientation.signs 32 0x82b682a6a2b5b294b97442a3a243b7428271a2b042b086a0b4a0b2a042a0ba80b480a840a340a2403240213086baa0b8b0a842969286b0624231a84032402130a0b882b642969286b2a3a243b06242313240213082b642969286b2a3a24342313240213086bab3a8b0a882b642969286b2a3718398738743a243814380434231a84032402130431086bab3a882b642969286b2a398738743a243a04380438271a34142314031)) = box10458_10_gram39_run32 := by decide +kernel

private def box10458_10_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram39_run32.bind (run row10458Orientation.signs 32 0x82b682a6a2b5b294b97442a3a243b7428271a2b042b086a0b4a0b2a042a0ba80b480a840a340a2403240213086baa0b8b0a842969286b0624231a84032402130a0b882b642969286b2a3a243b06242313240213082b642969286b2a3a24342313240213086ba))).map Grid.toRows)
private def box10458_10_gram39_run64 : Option (Grid 12) := box10458_10_gram39_run64Rows.map Grid.ofRows
private theorem box10458_10_gram39_run64_eq : (box10458_10_gram39_run32.bind (run row10458Orientation.signs 32 0x82b682a6a2b5b294b97442a3a243b7428271a2b042b086a0b4a0b2a042a0ba80b480a840a340a2403240213086baa0b8b0a842969286b0624231a84032402130a0b882b642969286b2a3a243b06242313240213082b642969286b2a3a24342313240213086ba)) = box10458_10_gram39_run64 := by decide +kernel

private def box10458_10_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram39_run64.bind (run row10458Orientation.signs 19 0x82b682a6a2b5b294b97442a3a243b7428271a2b042b086a0b4a0b2a042a0ba80b480a840a340))).map Grid.toRows)
private def box10458_10_gram39_run96 : Option (Grid 12) := box10458_10_gram39_run96Rows.map Grid.ofRows
private theorem box10458_10_gram39_run96_eq : (box10458_10_gram39_run64.bind (run row10458Orientation.signs 19 0x82b682a6a2b5b294b97442a3a243b7428271a2b042b086a0b4a0b2a042a0ba80b480a840a340)) = box10458_10_gram39_run96 := by decide +kernel

private theorem box10458_10_gram39_run : box10458_10_gram38_left.bind (run row10458Orientation.signs 115 0x82b682a6a2b5b294b97442a3a243b7428271a2b042b086a0b4a0b2a042a0ba80b480a840a340a2403240213086baa0b8b0a842969286b0624231a84032402130a0b882b642969286b2a3a243b06242313240213082b642969286b2a3a24342313240213086bab3a8b0a882b642969286b2a3718398738743a243814380434231a84032402130431086bab3a882b642969286b2a398738743a243a04380438271a341423140313290a8402130431086bab3a882b690a4b2a3a243a0438043a34142314031a84032402130431086bab3a8a397a0438043a341a04142314031a840324021304310) = box10458_10_gram39_run96 :=
  run_from_eq row10458Orientation.signs 32 83 0x82b682a6a2b5b294b97442a3a243b7428271a2b042b086a0b4a0b2a042a0ba80b480a840a340a2403240213086baa0b8b0a842969286b0624231a84032402130a0b882b642969286b2a3a243b06242313240213082b642969286b2a3a24342313240213086bab3a8b0a882b642969286b2a3718398738743a243814380434231a84032402130431086bab3a882b642969286b2a398738743a243a04380438271a341423140313290a8402130431086bab3a882b690a4b2a3a243a0438043a34142314031a84032402130431086bab3a8a397a0438043a341a04142314031a840324021304310 box10458_10_gram39_run0_eq (run_from_eq row10458Orientation.signs 32 51 0x82b682a6a2b5b294b97442a3a243b7428271a2b042b086a0b4a0b2a042a0ba80b480a840a340a2403240213086baa0b8b0a842969286b0624231a84032402130a0b882b642969286b2a3a243b06242313240213082b642969286b2a3a24342313240213086bab3a8b0a882b642969286b2a3718398738743a243814380434231a84032402130431086bab3a882b642969286b2a398738743a243a04380438271a34142314031 box10458_10_gram39_run32_eq (run_from_eq row10458Orientation.signs 32 19 0x82b682a6a2b5b294b97442a3a243b7428271a2b042b086a0b4a0b2a042a0ba80b480a840a340a2403240213086baa0b8b0a842969286b0624231a84032402130a0b882b642969286b2a3a243b06242313240213082b642969286b2a3a24342313240213086ba box10458_10_gram39_run64_eq (box10458_10_gram39_run96_eq)))

def box10458_10_gram39 : Tree 12 := .close 115 0x82b682a6a2b5b294b97442a3a243b7428271a2b042b086a0b4a0b2a042a0ba80b480a840a340a2403240213086baa0b8b0a842969286b0624231a84032402130a0b882b642969286b2a3a243b06242313240213082b642969286b2a3a24342313240213086bab3a8b0a882b642969286b2a3718398738743a243814380434231a84032402130431086bab3a882b642969286b2a398738743a243a04380438271a341423140313290a8402130431086bab3a882b690a4b2a3a243a0438043a34142314031a84032402130431086bab3a8a397a0438043a341a04142314031a840324021304310
private theorem box10458_10_gram39_checked : box10458_10_gram39.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box10458_10_gram39_run (by decide +kernel)

private def box10458_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram38_right.bind (run row10458Orientation.signs 6 0x30a4a394a094907370439372))).map Grid.toRows)
private def box10458_10_gram40_run0 : Option (Grid 12) := box10458_10_gram40_run0Rows.map Grid.ofRows
private theorem box10458_10_gram40_run0_eq : (box10458_10_gram38_right.bind (run row10458Orientation.signs 6 0x30a4a394a094907370439372)) = box10458_10_gram40_run0 := by decide +kernel

private theorem box10458_10_gram40_run : box10458_10_gram38_right.bind (run row10458Orientation.signs 6 0x30a4a394a094907370439372) = box10458_10_gram40_run0 :=
  box10458_10_gram40_run0_eq

def box10458_10_gram40 : Tree 12 := .close 6 0x30a4a394a094907370439372
private theorem box10458_10_gram40_checked : box10458_10_gram40.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box10458_10_gram40_run (by decide +kernel)

def box10458_10_gram38 : Tree 12 := .split 66 0xa19771838743a0438043a341a04142314031324021304310a197b0a6a7414231403132402130431060a8718387438143a043a341a04142314031324021304310a197a7418231423140313240823021304310a198987471838743814380434231403132402130431042314031327087402130431070437032403132704310704340314310 3 9 (-83593960667366) box10458_10_gram39 box10458_10_gram40
private theorem box10458_10_gram38_checked : box10458_10_gram38.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box10458_10_gram38_run box10458_10_gram38_left_eq box10458_10_gram38_right_eq box10458_10_gram39_checked box10458_10_gram40_checked

def box10458_10_gram12 : Tree 12 := .split 20 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380 3 4 (98204838982913) box10458_10_gram13 box10458_10_gram38
theorem box10458_10_gram12_checked : box10458_10_gram12.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box10458_10_gram12_run box10458_10_gram12_left_eq box10458_10_gram12_right_eq box10458_10_gram13_checked box10458_10_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
