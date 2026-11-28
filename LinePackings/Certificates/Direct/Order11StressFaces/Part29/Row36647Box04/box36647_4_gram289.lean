module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

/-! # Gram checks for row 36647 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_4_gram289_run : box36647_4_gram1_right.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram1_right :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram1_right

private def box36647_4_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram1_right 0 0 5 6 (93839636603959) false).map Grid.toRows)
private def box36647_4_gram289_left : Option (Grid 11) := box36647_4_gram289_leftRows.map Grid.ofRows
private theorem box36647_4_gram289_left_eq : splitChild? row36647Orientation.signs box36647_4_gram1_right 0 0 5 6 (93839636603959) false = box36647_4_gram289_left := by decide +kernel

private def box36647_4_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram1_right 0 0 5 6 (93839636603959) true).map Grid.toRows)
private def box36647_4_gram289_right : Option (Grid 11) := box36647_4_gram289_rightRows.map Grid.ofRows
private theorem box36647_4_gram289_right_eq : splitChild? row36647Orientation.signs box36647_4_gram1_right 0 0 5 6 (93839636603959) true = box36647_4_gram289_right := by decide +kernel

private def box36647_4_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram289_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_4_gram290_run0 : Option (Grid 11) := box36647_4_gram290_run0Rows.map Grid.ofRows
private theorem box36647_4_gram290_run0_eq : (box36647_4_gram289_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_4_gram290_run0 := by decide +kernel

private theorem box36647_4_gram290_run : box36647_4_gram289_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_4_gram290_run0 :=
  box36647_4_gram290_run0_eq

private def box36647_4_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram290_run0 0 0 4 5 (42575925275774) false).map Grid.toRows)
private def box36647_4_gram290_left : Option (Grid 11) := box36647_4_gram290_leftRows.map Grid.ofRows
private theorem box36647_4_gram290_left_eq : splitChild? row36647Orientation.signs box36647_4_gram290_run0 0 0 4 5 (42575925275774) false = box36647_4_gram290_left := by decide +kernel

private def box36647_4_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram290_run0 0 0 4 5 (42575925275774) true).map Grid.toRows)
private def box36647_4_gram290_right : Option (Grid 11) := box36647_4_gram290_rightRows.map Grid.ofRows
private theorem box36647_4_gram290_right_eq : splitChild? row36647Orientation.signs box36647_4_gram290_run0 0 0 4 5 (42575925275774) true = box36647_4_gram290_right := by decide +kernel

private def box36647_4_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram290_left.bind (run row36647Orientation.signs 3 0x9154a4514251))).map Grid.toRows)
private def box36647_4_gram291_run0 : Option (Grid 11) := box36647_4_gram291_run0Rows.map Grid.ofRows
private theorem box36647_4_gram291_run0_eq : (box36647_4_gram290_left.bind (run row36647Orientation.signs 3 0x9154a4514251)) = box36647_4_gram291_run0 := by decide +kernel

private theorem box36647_4_gram291_run : box36647_4_gram290_left.bind (run row36647Orientation.signs 3 0x9154a4514251) = box36647_4_gram291_run0 :=
  box36647_4_gram291_run0_eq

private def box36647_4_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram291_run0 0 0 4 6 (-42575925275775) false).map Grid.toRows)
private def box36647_4_gram291_left : Option (Grid 11) := box36647_4_gram291_leftRows.map Grid.ofRows
private theorem box36647_4_gram291_left_eq : splitChild? row36647Orientation.signs box36647_4_gram291_run0 0 0 4 6 (-42575925275775) false = box36647_4_gram291_left := by decide +kernel

private def box36647_4_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram291_run0 0 0 4 6 (-42575925275775) true).map Grid.toRows)
private def box36647_4_gram291_right : Option (Grid 11) := box36647_4_gram291_rightRows.map Grid.ofRows
private theorem box36647_4_gram291_right_eq : splitChild? row36647Orientation.signs box36647_4_gram291_run0 0 0 4 6 (-42575925275775) true = box36647_4_gram291_right := by decide +kernel

private def box36647_4_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram291_left.bind (run row36647Orientation.signs 5 0x42a621a6619491549564))).map Grid.toRows)
private def box36647_4_gram292_run0 : Option (Grid 11) := box36647_4_gram292_run0Rows.map Grid.ofRows
private theorem box36647_4_gram292_run0_eq : (box36647_4_gram291_left.bind (run row36647Orientation.signs 5 0x42a621a6619491549564)) = box36647_4_gram292_run0 := by decide +kernel

private theorem box36647_4_gram292_run : box36647_4_gram291_left.bind (run row36647Orientation.signs 5 0x42a621a6619491549564) = box36647_4_gram292_run0 :=
  box36647_4_gram292_run0_eq

private def box36647_4_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram292_run0 0 0 5 6 (42575925275774) false).map Grid.toRows)
private def box36647_4_gram292_left : Option (Grid 11) := box36647_4_gram292_leftRows.map Grid.ofRows
private theorem box36647_4_gram292_left_eq : splitChild? row36647Orientation.signs box36647_4_gram292_run0 0 0 5 6 (42575925275774) false = box36647_4_gram292_left := by decide +kernel

private def box36647_4_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram292_run0 0 0 5 6 (42575925275774) true).map Grid.toRows)
private def box36647_4_gram292_right : Option (Grid 11) := box36647_4_gram292_rightRows.map Grid.ofRows
private theorem box36647_4_gram292_right_eq : splitChild? row36647Orientation.signs box36647_4_gram292_run0 0 0 5 6 (42575925275774) true = box36647_4_gram292_right := by decide +kernel

private def box36647_4_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram292_left.bind (run row36647Orientation.signs 8 0x90755074956470838073879274927092806250626052984286a1506190416041421092a682a54065a964856491648164915465a2a9626052a4615461502192a686a5a965a465a26521656194a96495648564915465a2a461546121a661a5a2659564))).map Grid.toRows)
private def box36647_4_gram293_run0 : Option (Grid 11) := box36647_4_gram293_run0Rows.map Grid.ofRows
private theorem box36647_4_gram293_run0_eq : (box36647_4_gram292_left.bind (run row36647Orientation.signs 8 0x90755074956470838073879274927092806250626052984286a1506190416041421092a682a54065a964856491648164915465a2a9626052a4615461502192a686a5a965a465a26521656194a96495648564915465a2a461546121a661a5a2659564)) = box36647_4_gram293_run0 := by decide +kernel

private def box36647_4_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram293_run0.bind (run row36647Orientation.signs 8 0x90755074956470838073879274927092806250626052984286a1506190416041421092a682a54065a964856491648164915465a2a9626052a4615461502192a686a5a965a465a26521656194a96495648564))).map Grid.toRows)
private def box36647_4_gram293_run8 : Option (Grid 11) := box36647_4_gram293_run8Rows.map Grid.ofRows
private theorem box36647_4_gram293_run8_eq : (box36647_4_gram293_run0.bind (run row36647Orientation.signs 8 0x90755074956470838073879274927092806250626052984286a1506190416041421092a682a54065a964856491648164915465a2a9626052a4615461502192a686a5a965a465a26521656194a96495648564)) = box36647_4_gram293_run8 := by decide +kernel

private def box36647_4_gram293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram293_run8.bind (run row36647Orientation.signs 8 0x90755074956470838073879274927092806250626052984286a1506190416041421092a682a54065a964856491648164915465a2a9626052a4615461502192a686a5))).map Grid.toRows)
private def box36647_4_gram293_run16 : Option (Grid 11) := box36647_4_gram293_run16Rows.map Grid.ofRows
private theorem box36647_4_gram293_run16_eq : (box36647_4_gram293_run8.bind (run row36647Orientation.signs 8 0x90755074956470838073879274927092806250626052984286a1506190416041421092a682a54065a964856491648164915465a2a9626052a4615461502192a686a5)) = box36647_4_gram293_run16 := by decide +kernel

private def box36647_4_gram293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram293_run16.bind (run row36647Orientation.signs 8 0x90755074956470838073879274927092806250626052984286a1506190416041421092a682a54065a9648564916481649154))).map Grid.toRows)
private def box36647_4_gram293_run24 : Option (Grid 11) := box36647_4_gram293_run24Rows.map Grid.ofRows
private theorem box36647_4_gram293_run24_eq : (box36647_4_gram293_run16.bind (run row36647Orientation.signs 8 0x90755074956470838073879274927092806250626052984286a1506190416041421092a682a54065a9648564916481649154)) = box36647_4_gram293_run24 := by decide +kernel

private def box36647_4_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram293_run24.bind (run row36647Orientation.signs 8 0x90755074956470838073879274927092806250626052984286a15061904160414210))).map Grid.toRows)
private def box36647_4_gram293_run32 : Option (Grid 11) := box36647_4_gram293_run32Rows.map Grid.ofRows
private theorem box36647_4_gram293_run32_eq : (box36647_4_gram293_run24.bind (run row36647Orientation.signs 8 0x90755074956470838073879274927092806250626052984286a15061904160414210)) = box36647_4_gram293_run32 := by decide +kernel

private def box36647_4_gram293_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram293_run32.bind (run row36647Orientation.signs 8 0x907550749564708380738792749270928062))).map Grid.toRows)
private def box36647_4_gram293_run40 : Option (Grid 11) := box36647_4_gram293_run40Rows.map Grid.ofRows
private theorem box36647_4_gram293_run40_eq : (box36647_4_gram293_run32.bind (run row36647Orientation.signs 8 0x907550749564708380738792749270928062)) = box36647_4_gram293_run40 := by decide +kernel

private def box36647_4_gram293_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram293_run40.bind (run row36647Orientation.signs 1 0x9075))).map Grid.toRows)
private def box36647_4_gram293_run48 : Option (Grid 11) := box36647_4_gram293_run48Rows.map Grid.ofRows
private theorem box36647_4_gram293_run48_eq : (box36647_4_gram293_run40.bind (run row36647Orientation.signs 1 0x9075)) = box36647_4_gram293_run48 := by decide +kernel

private theorem box36647_4_gram293_run : box36647_4_gram292_left.bind (run row36647Orientation.signs 49 0x90755074956470838073879274927092806250626052984286a1506190416041421092a682a54065a964856491648164915465a2a9626052a4615461502192a686a5a965a465a26521656194a96495648564915465a2a461546121a661a5a2659564) = box36647_4_gram293_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x90755074956470838073879274927092806250626052984286a1506190416041421092a682a54065a964856491648164915465a2a9626052a4615461502192a686a5a965a465a26521656194a96495648564915465a2a461546121a661a5a2659564 box36647_4_gram293_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x90755074956470838073879274927092806250626052984286a1506190416041421092a682a54065a964856491648164915465a2a9626052a4615461502192a686a5a965a465a26521656194a96495648564 box36647_4_gram293_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x90755074956470838073879274927092806250626052984286a1506190416041421092a682a54065a964856491648164915465a2a9626052a4615461502192a686a5 box36647_4_gram293_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x90755074956470838073879274927092806250626052984286a1506190416041421092a682a54065a9648564916481649154 box36647_4_gram293_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x90755074956470838073879274927092806250626052984286a15061904160414210 box36647_4_gram293_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x907550749564708380738792749270928062 box36647_4_gram293_run40_eq (box36647_4_gram293_run48_eq))))))

def box36647_4_gram293 : Tree 11 := .close 49 0x90755074956470838073879274927092806250626052984286a1506190416041421092a682a54065a964856491648164915465a2a9626052a4615461502192a686a5a965a465a26521656194a96495648564915465a2a461546121a661a5a2659564
private theorem box36647_4_gram293_checked : box36647_4_gram293.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram292_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram293_run (by decide +kernel)

private def box36647_4_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram292_right.bind (run row36647Orientation.signs 2 0x21a66152))).map Grid.toRows)
private def box36647_4_gram294_run0 : Option (Grid 11) := box36647_4_gram294_run0Rows.map Grid.ofRows
private theorem box36647_4_gram294_run0_eq : (box36647_4_gram292_right.bind (run row36647Orientation.signs 2 0x21a66152)) = box36647_4_gram294_run0 := by decide +kernel

private theorem box36647_4_gram294_run : box36647_4_gram292_right.bind (run row36647Orientation.signs 2 0x21a66152) = box36647_4_gram294_run0 :=
  box36647_4_gram294_run0_eq

private def box36647_4_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram294_run0 0 0 5 6 (68207780939866) false).map Grid.toRows)
private def box36647_4_gram294_left : Option (Grid 11) := box36647_4_gram294_leftRows.map Grid.ofRows
private theorem box36647_4_gram294_left_eq : splitChild? row36647Orientation.signs box36647_4_gram294_run0 0 0 5 6 (68207780939866) false = box36647_4_gram294_left := by decide +kernel

private def box36647_4_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram294_run0 0 0 5 6 (68207780939866) true).map Grid.toRows)
private def box36647_4_gram294_right : Option (Grid 11) := box36647_4_gram294_rightRows.map Grid.ofRows
private theorem box36647_4_gram294_right_eq : splitChild? row36647Orientation.signs box36647_4_gram294_run0 0 0 5 6 (68207780939866) true = box36647_4_gram294_right := by decide +kernel

private def box36647_4_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram294_left.bind (run row36647Orientation.signs 8 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a154615061312063104210321092a682a540656194a9649864856481649154605450626052a4615461506160413120321086a540656194956485649154605454615021312086a5a2652165619495648564915461525461))).map Grid.toRows)
private def box36647_4_gram295_run0 : Option (Grid 11) := box36647_4_gram295_run0Rows.map Grid.ofRows
private theorem box36647_4_gram295_run0_eq : (box36647_4_gram294_left.bind (run row36647Orientation.signs 8 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a154615061312063104210321092a682a540656194a9649864856481649154605450626052a4615461506160413120321086a540656194956485649154605454615021312086a5a2652165619495648564915461525461)) = box36647_4_gram295_run0 := by decide +kernel

private def box36647_4_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram295_run0.bind (run row36647Orientation.signs 8 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a154615061312063104210321092a682a540656194a9649864856481649154605450626052a4615461506160413120321086a540656194956485649154605454615021312086a5))).map Grid.toRows)
private def box36647_4_gram295_run8 : Option (Grid 11) := box36647_4_gram295_run8Rows.map Grid.ofRows
private theorem box36647_4_gram295_run8_eq : (box36647_4_gram295_run0.bind (run row36647Orientation.signs 8 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a154615061312063104210321092a682a540656194a9649864856481649154605450626052a4615461506160413120321086a540656194956485649154605454615021312086a5)) = box36647_4_gram295_run8 := by decide +kernel

private def box36647_4_gram295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram295_run8.bind (run row36647Orientation.signs 8 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a154615061312063104210321092a682a540656194a9649864856481649154605450626052a4615461506160413120321086a540656194))).map Grid.toRows)
private def box36647_4_gram295_run16 : Option (Grid 11) := box36647_4_gram295_run16Rows.map Grid.ofRows
private theorem box36647_4_gram295_run16_eq : (box36647_4_gram295_run8.bind (run row36647Orientation.signs 8 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a154615061312063104210321092a682a540656194a9649864856481649154605450626052a4615461506160413120321086a540656194)) = box36647_4_gram295_run16 := by decide +kernel

private def box36647_4_gram295_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram295_run16.bind (run row36647Orientation.signs 8 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a154615061312063104210321092a682a540656194a9649864856481649154605450626052a461))).map Grid.toRows)
private def box36647_4_gram295_run24 : Option (Grid 11) := box36647_4_gram295_run24Rows.map Grid.ofRows
private theorem box36647_4_gram295_run24_eq : (box36647_4_gram295_run16.bind (run row36647Orientation.signs 8 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a154615061312063104210321092a682a540656194a9649864856481649154605450626052a461)) = box36647_4_gram295_run24 := by decide +kernel

private def box36647_4_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram295_run24.bind (run row36647Orientation.signs 8 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a154615061312063104210321092a682a540656194a964))).map Grid.toRows)
private def box36647_4_gram295_run32 : Option (Grid 11) := box36647_4_gram295_run32Rows.map Grid.ofRows
private theorem box36647_4_gram295_run32_eq : (box36647_4_gram295_run24.bind (run row36647Orientation.signs 8 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a154615061312063104210321092a682a540656194a964)) = box36647_4_gram295_run32 := by decide +kernel

private def box36647_4_gram295_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram295_run32.bind (run row36647Orientation.signs 8 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a1546150613120))).map Grid.toRows)
private def box36647_4_gram295_run40 : Option (Grid 11) := box36647_4_gram295_run40Rows.map Grid.ofRows
private theorem box36647_4_gram295_run40_eq : (box36647_4_gram295_run32.bind (run row36647Orientation.signs 8 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a1546150613120)) = box36647_4_gram295_run40 := by decide +kernel

private def box36647_4_gram295_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram295_run40.bind (run row36647Orientation.signs 8 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372))).map Grid.toRows)
private def box36647_4_gram295_run48 : Option (Grid 11) := box36647_4_gram295_run48Rows.map Grid.ofRows
private theorem box36647_4_gram295_run48_eq : (box36647_4_gram295_run40.bind (run row36647Orientation.signs 8 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372)) = box36647_4_gram295_run48 := by decide +kernel

private def box36647_4_gram295_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram295_run48.bind (run row36647Orientation.signs 8 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a165619498648564))).map Grid.toRows)
private def box36647_4_gram295_run56 : Option (Grid 11) := box36647_4_gram295_run56Rows.map Grid.ofRows
private theorem box36647_4_gram295_run56_eq : (box36647_4_gram295_run48.bind (run row36647Orientation.signs 8 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a165619498648564)) = box36647_4_gram295_run56 := by decide +kernel

private def box36647_4_gram295_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram295_run56.bind (run row36647Orientation.signs 8 0x7063769270926092907263a1a381904160413120321032986198))).map Grid.toRows)
private def box36647_4_gram295_run64 : Option (Grid 11) := box36647_4_gram295_run64Rows.map Grid.ofRows
private theorem box36647_4_gram295_run64_eq : (box36647_4_gram295_run56.bind (run row36647Orientation.signs 8 0x7063769270926092907263a1a381904160413120321032986198)) = box36647_4_gram295_run64 := by decide +kernel

private def box36647_4_gram295_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram295_run64.bind (run row36647Orientation.signs 5 0x70637692709260929072))).map Grid.toRows)
private def box36647_4_gram295_run72 : Option (Grid 11) := box36647_4_gram295_run72Rows.map Grid.ofRows
private theorem box36647_4_gram295_run72_eq : (box36647_4_gram295_run64.bind (run row36647Orientation.signs 5 0x70637692709260929072)) = box36647_4_gram295_run72 := by decide +kernel

private theorem box36647_4_gram295_run : box36647_4_gram294_left.bind (run row36647Orientation.signs 77 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a154615061312063104210321092a682a540656194a9649864856481649154605450626052a4615461506160413120321086a540656194956485649154605454615021312086a5a2652165619495648564915461525461) = box36647_4_gram295_run72 :=
  run_from_eq row36647Orientation.signs 8 69 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a154615061312063104210321092a682a540656194a9649864856481649154605450626052a4615461506160413120321086a540656194956485649154605454615021312086a5a2652165619495648564915461525461 box36647_4_gram295_run0_eq (run_from_eq row36647Orientation.signs 8 61 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a154615061312063104210321092a682a540656194a9649864856481649154605450626052a4615461506160413120321086a540656194956485649154605454615021312086a5 box36647_4_gram295_run8_eq (run_from_eq row36647Orientation.signs 8 53 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a154615061312063104210321092a682a540656194a9649864856481649154605450626052a4615461506160413120321086a540656194 box36647_4_gram295_run16_eq (run_from_eq row36647Orientation.signs 8 45 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a154615061312063104210321092a682a540656194a9649864856481649154605450626052a461 box36647_4_gram295_run24_eq (run_from_eq row36647Orientation.signs 8 37 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a154615061312063104210321092a682a540656194a964 box36647_4_gram295_run32_eq (run_from_eq row36647Orientation.signs 8 29 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a1546150613120 box36647_4_gram295_run40_eq (run_from_eq row36647Orientation.signs 8 21 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372 box36647_4_gram295_run48_eq (run_from_eq row36647Orientation.signs 8 13 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a165619498648564 box36647_4_gram295_run56_eq (run_from_eq row36647Orientation.signs 8 5 0x7063769270926092907263a1a381904160413120321032986198 box36647_4_gram295_run64_eq (box36647_4_gram295_run72_eq)))))))))

def box36647_4_gram295 : Tree 11 := .close 77 0x7063769270926092907263a1a38190416041312032103298619882969286918682a5a16561949864856482649164816476547083879274929372806264526052984286a154615061312063104210321092a682a540656194a9649864856481649154605450626052a4615461506160413120321086a540656194956485649154605454615021312086a5a2652165619495648564915461525461
private theorem box36647_4_gram295_checked : box36647_4_gram295.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram294_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram295_run (by decide +kernel)

private def box36647_4_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram294_right.bind (run row36647Orientation.signs 8 0x1065506460545462506260525061604142104065619491546054504240515021426521656194956464526152))).map Grid.toRows)
private def box36647_4_gram296_run0 : Option (Grid 11) := box36647_4_gram296_run0Rows.map Grid.ofRows
private theorem box36647_4_gram296_run0_eq : (box36647_4_gram294_right.bind (run row36647Orientation.signs 8 0x1065506460545462506260525061604142104065619491546054504240515021426521656194956464526152)) = box36647_4_gram296_run0 := by decide +kernel

private def box36647_4_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram296_run0.bind (run row36647Orientation.signs 8 0x10655064605454625062605250616041421040656194915460545042))).map Grid.toRows)
private def box36647_4_gram296_run8 : Option (Grid 11) := box36647_4_gram296_run8Rows.map Grid.ofRows
private theorem box36647_4_gram296_run8_eq : (box36647_4_gram296_run0.bind (run row36647Orientation.signs 8 0x10655064605454625062605250616041421040656194915460545042)) = box36647_4_gram296_run8 := by decide +kernel

private def box36647_4_gram296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram296_run8.bind (run row36647Orientation.signs 6 0x106550646054546250626052))).map Grid.toRows)
private def box36647_4_gram296_run16 : Option (Grid 11) := box36647_4_gram296_run16Rows.map Grid.ofRows
private theorem box36647_4_gram296_run16_eq : (box36647_4_gram296_run8.bind (run row36647Orientation.signs 6 0x106550646054546250626052)) = box36647_4_gram296_run16 := by decide +kernel

private theorem box36647_4_gram296_run : box36647_4_gram294_right.bind (run row36647Orientation.signs 22 0x1065506460545462506260525061604142104065619491546054504240515021426521656194956464526152) = box36647_4_gram296_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x1065506460545462506260525061604142104065619491546054504240515021426521656194956464526152 box36647_4_gram296_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x10655064605454625062605250616041421040656194915460545042 box36647_4_gram296_run8_eq (box36647_4_gram296_run16_eq))

def box36647_4_gram296 : Tree 11 := .close 22 0x1065506460545462506260525061604142104065619491546054504240515021426521656194956464526152
private theorem box36647_4_gram296_checked : box36647_4_gram296.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram294_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram296_run (by decide +kernel)

def box36647_4_gram294 : Tree 11 := .split 2 0x21a66152 5 6 (68207780939866) box36647_4_gram295 box36647_4_gram296
private theorem box36647_4_gram294_checked : box36647_4_gram294.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram292_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram294_run box36647_4_gram294_left_eq box36647_4_gram294_right_eq box36647_4_gram295_checked box36647_4_gram296_checked

def box36647_4_gram292 : Tree 11 := .split 5 0x42a621a6619491549564 5 6 (42575925275774) box36647_4_gram293 box36647_4_gram294
private theorem box36647_4_gram292_checked : box36647_4_gram292.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram291_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram292_run box36647_4_gram292_left_eq box36647_4_gram292_right_eq box36647_4_gram293_checked box36647_4_gram294_checked

private def box36647_4_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram291_right.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a6429661a5a964a962a46292a64296a2656184a964a462a452654292a642968194a9649864))).map Grid.toRows)
private def box36647_4_gram297_run0 : Option (Grid 11) := box36647_4_gram297_run0Rows.map Grid.ofRows
private theorem box36647_4_gram297_run0_eq : (box36647_4_gram291_right.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a6429661a5a964a962a46292a64296a2656184a964a462a452654292a642968194a9649864)) = box36647_4_gram297_run0 := by decide +kernel

private def box36647_4_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram297_run0.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a6429661a5a964a962a46292a64296a2656184a964))).map Grid.toRows)
private def box36647_4_gram297_run8 : Option (Grid 11) := box36647_4_gram297_run8Rows.map Grid.ofRows
private theorem box36647_4_gram297_run8_eq : (box36647_4_gram297_run0.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a6429661a5a964a962a46292a64296a2656184a964)) = box36647_4_gram297_run8 := by decide +kernel

private def box36647_4_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram297_run8.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a6429661a5))).map Grid.toRows)
private def box36647_4_gram297_run16 : Option (Grid 11) := box36647_4_gram297_run16Rows.map Grid.ofRows
private theorem box36647_4_gram297_run16_eq : (box36647_4_gram297_run8.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a6429661a5)) = box36647_4_gram297_run16 := by decide +kernel

private def box36647_4_gram297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram297_run16.bind (run row36647Orientation.signs 2 0x42104065))).map Grid.toRows)
private def box36647_4_gram297_run24 : Option (Grid 11) := box36647_4_gram297_run24Rows.map Grid.ofRows
private theorem box36647_4_gram297_run24_eq : (box36647_4_gram297_run16.bind (run row36647Orientation.signs 2 0x42104065)) = box36647_4_gram297_run24 := by decide +kernel

private theorem box36647_4_gram297_run : box36647_4_gram291_right.bind (run row36647Orientation.signs 26 0x42104065504250214296219492a691a6429661a5a964a962a46292a64296a2656184a964a462a452654292a642968194a9649864) = box36647_4_gram297_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x42104065504250214296219492a691a6429661a5a964a962a46292a64296a2656184a964a462a452654292a642968194a9649864 box36647_4_gram297_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x42104065504250214296219492a691a6429661a5a964a962a46292a64296a2656184a964 box36647_4_gram297_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x42104065504250214296219492a691a6429661a5 box36647_4_gram297_run16_eq (box36647_4_gram297_run24_eq)))

def box36647_4_gram297 : Tree 11 := .close 26 0x42104065504250214296219492a691a6429661a5a964a962a46292a64296a2656184a964a462a452654292a642968194a9649864
private theorem box36647_4_gram297_checked : box36647_4_gram297.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram291_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram297_run (by decide +kernel)

def box36647_4_gram291 : Tree 11 := .split 3 0x9154a4514251 4 6 (-42575925275775) box36647_4_gram292 box36647_4_gram297
private theorem box36647_4_gram291_checked : box36647_4_gram291.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram290_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram291_run box36647_4_gram291_left_eq box36647_4_gram291_right_eq box36647_4_gram292_checked box36647_4_gram297_checked

private def box36647_4_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram290_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_4_gram298_run0 : Option (Grid 11) := box36647_4_gram298_run0Rows.map Grid.ofRows
private theorem box36647_4_gram298_run0_eq : (box36647_4_gram290_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_4_gram298_run0 := by decide +kernel

private theorem box36647_4_gram298_run : box36647_4_gram290_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_4_gram298_run0 :=
  box36647_4_gram298_run0_eq

private def box36647_4_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram298_run0 0 0 4 6 (-42575925275775) false).map Grid.toRows)
private def box36647_4_gram298_left : Option (Grid 11) := box36647_4_gram298_leftRows.map Grid.ofRows
private theorem box36647_4_gram298_left_eq : splitChild? row36647Orientation.signs box36647_4_gram298_run0 0 0 4 6 (-42575925275775) false = box36647_4_gram298_left := by decide +kernel

private def box36647_4_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram298_run0 0 0 4 6 (-42575925275775) true).map Grid.toRows)
private def box36647_4_gram298_right : Option (Grid 11) := box36647_4_gram298_rightRows.map Grid.ofRows
private theorem box36647_4_gram298_right_eq : splitChild? row36647Orientation.signs box36647_4_gram298_run0 0 0 4 6 (-42575925275775) true = box36647_4_gram298_right := by decide +kernel

private theorem box36647_4_gram299_run : box36647_4_gram298_left.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram298_left :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram298_left

private def box36647_4_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram298_left 0 0 5 6 (41309993869393) false).map Grid.toRows)
private def box36647_4_gram299_left : Option (Grid 11) := box36647_4_gram299_leftRows.map Grid.ofRows
private theorem box36647_4_gram299_left_eq : splitChild? row36647Orientation.signs box36647_4_gram298_left 0 0 5 6 (41309993869393) false = box36647_4_gram299_left := by decide +kernel

private def box36647_4_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram298_left 0 0 5 6 (41309993869393) true).map Grid.toRows)
private def box36647_4_gram299_right : Option (Grid 11) := box36647_4_gram299_rightRows.map Grid.ofRows
private theorem box36647_4_gram299_right_eq : splitChild? row36647Orientation.signs box36647_4_gram298_left 0 0 5 6 (41309993869393) true = box36647_4_gram299_right := by decide +kernel

private def box36647_4_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram299_left.bind (run row36647Orientation.signs 8 0x524121a64265a165216561949154615465a242a661a5a2659564))).map Grid.toRows)
private def box36647_4_gram300_run0 : Option (Grid 11) := box36647_4_gram300_run0Rows.map Grid.ofRows
private theorem box36647_4_gram300_run0_eq : (box36647_4_gram299_left.bind (run row36647Orientation.signs 8 0x524121a64265a165216561949154615465a242a661a5a2659564)) = box36647_4_gram300_run0 := by decide +kernel

private def box36647_4_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram300_run0.bind (run row36647Orientation.signs 5 0x524121a64265a1652165))).map Grid.toRows)
private def box36647_4_gram300_run8 : Option (Grid 11) := box36647_4_gram300_run8Rows.map Grid.ofRows
private theorem box36647_4_gram300_run8_eq : (box36647_4_gram300_run0.bind (run row36647Orientation.signs 5 0x524121a64265a1652165)) = box36647_4_gram300_run8 := by decide +kernel

private theorem box36647_4_gram300_run : box36647_4_gram299_left.bind (run row36647Orientation.signs 13 0x524121a64265a165216561949154615465a242a661a5a2659564) = box36647_4_gram300_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x524121a64265a165216561949154615465a242a661a5a2659564 box36647_4_gram300_run0_eq (box36647_4_gram300_run8_eq)

def box36647_4_gram300 : Tree 11 := .close 13 0x524121a64265a165216561949154615465a242a661a5a2659564
private theorem box36647_4_gram300_checked : box36647_4_gram300.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram299_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram300_run (by decide +kernel)

private def box36647_4_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram299_right.bind (run row36647Orientation.signs 8 0x51949564916461545462645261526542425121a661a542656194915464526542425121a661a5619495649154645242a695646452654242a6645242a6a465))).map Grid.toRows)
private def box36647_4_gram301_run0 : Option (Grid 11) := box36647_4_gram301_run0Rows.map Grid.ofRows
private theorem box36647_4_gram301_run0_eq : (box36647_4_gram299_right.bind (run row36647Orientation.signs 8 0x51949564916461545462645261526542425121a661a542656194915464526542425121a661a5619495649154645242a695646452654242a6645242a6a465)) = box36647_4_gram301_run0 := by decide +kernel

private def box36647_4_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram301_run0.bind (run row36647Orientation.signs 8 0x51949564916461545462645261526542425121a661a542656194915464526542425121a661a56194956491546452))).map Grid.toRows)
private def box36647_4_gram301_run8 : Option (Grid 11) := box36647_4_gram301_run8Rows.map Grid.ofRows
private theorem box36647_4_gram301_run8_eq : (box36647_4_gram301_run0.bind (run row36647Orientation.signs 8 0x51949564916461545462645261526542425121a661a542656194915464526542425121a661a56194956491546452)) = box36647_4_gram301_run8 := by decide +kernel

private def box36647_4_gram301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram301_run8.bind (run row36647Orientation.signs 8 0x51949564916461545462645261526542425121a661a54265619491546452))).map Grid.toRows)
private def box36647_4_gram301_run16 : Option (Grid 11) := box36647_4_gram301_run16Rows.map Grid.ofRows
private theorem box36647_4_gram301_run16_eq : (box36647_4_gram301_run8.bind (run row36647Orientation.signs 8 0x51949564916461545462645261526542425121a661a54265619491546452)) = box36647_4_gram301_run16 := by decide +kernel

private def box36647_4_gram301_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram301_run16.bind (run row36647Orientation.signs 7 0x5194956491646154546264526152))).map Grid.toRows)
private def box36647_4_gram301_run24 : Option (Grid 11) := box36647_4_gram301_run24Rows.map Grid.ofRows
private theorem box36647_4_gram301_run24_eq : (box36647_4_gram301_run16.bind (run row36647Orientation.signs 7 0x5194956491646154546264526152)) = box36647_4_gram301_run24 := by decide +kernel

private theorem box36647_4_gram301_run : box36647_4_gram299_right.bind (run row36647Orientation.signs 31 0x51949564916461545462645261526542425121a661a542656194915464526542425121a661a5619495649154645242a695646452654242a6645242a6a465) = box36647_4_gram301_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x51949564916461545462645261526542425121a661a542656194915464526542425121a661a5619495649154645242a695646452654242a6645242a6a465 box36647_4_gram301_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x51949564916461545462645261526542425121a661a542656194915464526542425121a661a56194956491546452 box36647_4_gram301_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x51949564916461545462645261526542425121a661a54265619491546452 box36647_4_gram301_run16_eq (box36647_4_gram301_run24_eq)))

def box36647_4_gram301 : Tree 11 := .close 31 0x51949564916461545462645261526542425121a661a542656194915464526542425121a661a5619495649154645242a695646452654242a6645242a6a465
private theorem box36647_4_gram301_checked : box36647_4_gram301.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram299_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram301_run (by decide +kernel)

def box36647_4_gram299 : Tree 11 := .split 0 0x0 5 6 (41309993869393) box36647_4_gram300 box36647_4_gram301
private theorem box36647_4_gram299_checked : box36647_4_gram299.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram298_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram299_run box36647_4_gram299_left_eq box36647_4_gram299_right_eq box36647_4_gram300_checked box36647_4_gram301_checked

private def box36647_4_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram298_right.bind (run row36647Orientation.signs 8 0xa6526542425121a6429661a592a66184a964))).map Grid.toRows)
private def box36647_4_gram302_run0 : Option (Grid 11) := box36647_4_gram302_run0Rows.map Grid.ofRows
private theorem box36647_4_gram302_run0_eq : (box36647_4_gram298_right.bind (run row36647Orientation.signs 8 0xa6526542425121a6429661a592a66184a964)) = box36647_4_gram302_run0 := by decide +kernel

private def box36647_4_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram302_run0.bind (run row36647Orientation.signs 1 0xa652))).map Grid.toRows)
private def box36647_4_gram302_run8 : Option (Grid 11) := box36647_4_gram302_run8Rows.map Grid.ofRows
private theorem box36647_4_gram302_run8_eq : (box36647_4_gram302_run0.bind (run row36647Orientation.signs 1 0xa652)) = box36647_4_gram302_run8 := by decide +kernel

private theorem box36647_4_gram302_run : box36647_4_gram298_right.bind (run row36647Orientation.signs 9 0xa6526542425121a6429661a592a66184a964) = box36647_4_gram302_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa6526542425121a6429661a592a66184a964 box36647_4_gram302_run0_eq (box36647_4_gram302_run8_eq)

def box36647_4_gram302 : Tree 11 := .close 9 0xa6526542425121a6429661a592a66184a964
private theorem box36647_4_gram302_checked : box36647_4_gram302.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram298_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram302_run (by decide +kernel)

def box36647_4_gram298 : Tree 11 := .split 1 0x4251 4 6 (-42575925275775) box36647_4_gram299 box36647_4_gram302
private theorem box36647_4_gram298_checked : box36647_4_gram298.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram290_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram298_run box36647_4_gram298_left_eq box36647_4_gram298_right_eq box36647_4_gram299_checked box36647_4_gram302_checked

def box36647_4_gram290 : Tree 11 := .split 2 0xa2656152 4 5 (42575925275774) box36647_4_gram291 box36647_4_gram298
private theorem box36647_4_gram290_checked : box36647_4_gram290.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram289_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram290_run box36647_4_gram290_left_eq box36647_4_gram290_right_eq box36647_4_gram291_checked box36647_4_gram298_checked

private def box36647_4_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram289_right.bind (run row36647Orientation.signs 2 0x92767652))).map Grid.toRows)
private def box36647_4_gram303_run0 : Option (Grid 11) := box36647_4_gram303_run0Rows.map Grid.ofRows
private theorem box36647_4_gram303_run0_eq : (box36647_4_gram289_right.bind (run row36647Orientation.signs 2 0x92767652)) = box36647_4_gram303_run0 := by decide +kernel

private theorem box36647_4_gram303_run : box36647_4_gram289_right.bind (run row36647Orientation.signs 2 0x92767652) = box36647_4_gram303_run0 :=
  box36647_4_gram303_run0_eq

private def box36647_4_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram303_run0 0 0 4 5 (42575925275774) false).map Grid.toRows)
private def box36647_4_gram303_left : Option (Grid 11) := box36647_4_gram303_leftRows.map Grid.ofRows
private theorem box36647_4_gram303_left_eq : splitChild? row36647Orientation.signs box36647_4_gram303_run0 0 0 4 5 (42575925275774) false = box36647_4_gram303_left := by decide +kernel

private def box36647_4_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram303_run0 0 0 4 5 (42575925275774) true).map Grid.toRows)
private def box36647_4_gram303_right : Option (Grid 11) := box36647_4_gram303_rightRows.map Grid.ofRows
private theorem box36647_4_gram303_right_eq : splitChild? row36647Orientation.signs box36647_4_gram303_run0 0 0 4 5 (42575925275774) true = box36647_4_gram303_right := by decide +kernel

private def box36647_4_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram303_left.bind (run row36647Orientation.signs 4 0x6452429691544251))).map Grid.toRows)
private def box36647_4_gram304_run0 : Option (Grid 11) := box36647_4_gram304_run0Rows.map Grid.ofRows
private theorem box36647_4_gram304_run0_eq : (box36647_4_gram303_left.bind (run row36647Orientation.signs 4 0x6452429691544251)) = box36647_4_gram304_run0 := by decide +kernel

private theorem box36647_4_gram304_run : box36647_4_gram303_left.bind (run row36647Orientation.signs 4 0x6452429691544251) = box36647_4_gram304_run0 :=
  box36647_4_gram304_run0_eq

private def box36647_4_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram304_run0 0 0 5 6 (145103347932143) false).map Grid.toRows)
private def box36647_4_gram304_left : Option (Grid 11) := box36647_4_gram304_leftRows.map Grid.ofRows
private theorem box36647_4_gram304_left_eq : splitChild? row36647Orientation.signs box36647_4_gram304_run0 0 0 5 6 (145103347932143) false = box36647_4_gram304_left := by decide +kernel

private def box36647_4_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram304_run0 0 0 5 6 (145103347932143) true).map Grid.toRows)
private def box36647_4_gram304_right : Option (Grid 11) := box36647_4_gram304_rightRows.map Grid.ofRows
private theorem box36647_4_gram304_right_eq : splitChild? row36647Orientation.signs box36647_4_gram304_run0 0 0 5 6 (145103347932143) true = box36647_4_gram304_right := by decide +kernel

private def box36647_4_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram304_left.bind (run row36647Orientation.signs 8 0x41966194916464526152654242512165619491542154546264526152654242a621a621a5a465a265619464526152))).map Grid.toRows)
private def box36647_4_gram305_run0 : Option (Grid 11) := box36647_4_gram305_run0Rows.map Grid.ofRows
private theorem box36647_4_gram305_run0_eq : (box36647_4_gram304_left.bind (run row36647Orientation.signs 8 0x41966194916464526152654242512165619491542154546264526152654242a621a621a5a465a265619464526152)) = box36647_4_gram305_run0 := by decide +kernel

private def box36647_4_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram305_run0.bind (run row36647Orientation.signs 8 0x419661949164645261526542425121656194915421545462645261526542))).map Grid.toRows)
private def box36647_4_gram305_run8 : Option (Grid 11) := box36647_4_gram305_run8Rows.map Grid.ofRows
private theorem box36647_4_gram305_run8_eq : (box36647_4_gram305_run0.bind (run row36647Orientation.signs 8 0x419661949164645261526542425121656194915421545462645261526542)) = box36647_4_gram305_run8 := by decide +kernel

private def box36647_4_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram305_run8.bind (run row36647Orientation.signs 7 0x4196619491646452615265424251))).map Grid.toRows)
private def box36647_4_gram305_run16 : Option (Grid 11) := box36647_4_gram305_run16Rows.map Grid.ofRows
private theorem box36647_4_gram305_run16_eq : (box36647_4_gram305_run8.bind (run row36647Orientation.signs 7 0x4196619491646452615265424251)) = box36647_4_gram305_run16 := by decide +kernel

private theorem box36647_4_gram305_run : box36647_4_gram304_left.bind (run row36647Orientation.signs 23 0x41966194916464526152654242512165619491542154546264526152654242a621a621a5a465a265619464526152) = box36647_4_gram305_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x41966194916464526152654242512165619491542154546264526152654242a621a621a5a465a265619464526152 box36647_4_gram305_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x419661949164645261526542425121656194915421545462645261526542 box36647_4_gram305_run8_eq (box36647_4_gram305_run16_eq))

def box36647_4_gram305 : Tree 11 := .close 23 0x41966194916464526152654242512165619491542154546264526152654242a621a621a5a465a265619464526152
private theorem box36647_4_gram305_checked : box36647_4_gram305.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram304_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram305_run (by decide +kernel)

private def box36647_4_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram304_right.bind (run row36647Orientation.signs 8 0x62545462645265424265654242a6a465a265))).map Grid.toRows)
private def box36647_4_gram306_run0 : Option (Grid 11) := box36647_4_gram306_run0Rows.map Grid.ofRows
private theorem box36647_4_gram306_run0_eq : (box36647_4_gram304_right.bind (run row36647Orientation.signs 8 0x62545462645265424265654242a6a465a265)) = box36647_4_gram306_run0 := by decide +kernel

private def box36647_4_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram306_run0.bind (run row36647Orientation.signs 1 0x6254))).map Grid.toRows)
private def box36647_4_gram306_run8 : Option (Grid 11) := box36647_4_gram306_run8Rows.map Grid.ofRows
private theorem box36647_4_gram306_run8_eq : (box36647_4_gram306_run0.bind (run row36647Orientation.signs 1 0x6254)) = box36647_4_gram306_run8 := by decide +kernel

private theorem box36647_4_gram306_run : box36647_4_gram304_right.bind (run row36647Orientation.signs 9 0x62545462645265424265654242a6a465a265) = box36647_4_gram306_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x62545462645265424265654242a6a465a265 box36647_4_gram306_run0_eq (box36647_4_gram306_run8_eq)

def box36647_4_gram306 : Tree 11 := .close 9 0x62545462645265424265654242a6a465a265
private theorem box36647_4_gram306_checked : box36647_4_gram306.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram304_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram306_run (by decide +kernel)

def box36647_4_gram304 : Tree 11 := .split 4 0x6452429691544251 5 6 (145103347932143) box36647_4_gram305 box36647_4_gram306
private theorem box36647_4_gram304_checked : box36647_4_gram304.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram303_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram304_run box36647_4_gram304_left_eq box36647_4_gram304_right_eq box36647_4_gram305_checked box36647_4_gram306_checked

private def box36647_4_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram303_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_4_gram307_run0 : Option (Grid 11) := box36647_4_gram307_run0Rows.map Grid.ofRows
private theorem box36647_4_gram307_run0_eq : (box36647_4_gram303_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_4_gram307_run0 := by decide +kernel

private theorem box36647_4_gram307_run : box36647_4_gram303_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_4_gram307_run0 :=
  box36647_4_gram307_run0_eq

private def box36647_4_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram307_run0 0 0 4 6 (-42575925275775) false).map Grid.toRows)
private def box36647_4_gram307_left : Option (Grid 11) := box36647_4_gram307_leftRows.map Grid.ofRows
private theorem box36647_4_gram307_left_eq : splitChild? row36647Orientation.signs box36647_4_gram307_run0 0 0 4 6 (-42575925275775) false = box36647_4_gram307_left := by decide +kernel

private def box36647_4_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram307_run0 0 0 4 6 (-42575925275775) true).map Grid.toRows)
private def box36647_4_gram307_right : Option (Grid 11) := box36647_4_gram307_rightRows.map Grid.ofRows
private theorem box36647_4_gram307_right_eq : splitChild? row36647Orientation.signs box36647_4_gram307_run0 0 0 4 6 (-42575925275775) true = box36647_4_gram307_right := by decide +kernel

private theorem box36647_4_gram308_run : box36647_4_gram307_left.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram307_left :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram307_left

private def box36647_4_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram307_left 0 0 5 6 (145103347932143) false).map Grid.toRows)
private def box36647_4_gram308_left : Option (Grid 11) := box36647_4_gram308_leftRows.map Grid.ofRows
private theorem box36647_4_gram308_left_eq : splitChild? row36647Orientation.signs box36647_4_gram307_left 0 0 5 6 (145103347932143) false = box36647_4_gram308_left := by decide +kernel

private def box36647_4_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram307_left 0 0 5 6 (145103347932143) true).map Grid.toRows)
private def box36647_4_gram308_right : Option (Grid 11) := box36647_4_gram308_rightRows.map Grid.ofRows
private theorem box36647_4_gram308_right_eq : splitChild? row36647Orientation.signs box36647_4_gram307_left 0 0 5 6 (145103347932143) true = box36647_4_gram308_right := by decide +kernel

private def box36647_4_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram308_left.bind (run row36647Orientation.signs 5 0x6542425142a621a5a265))).map Grid.toRows)
private def box36647_4_gram309_run0 : Option (Grid 11) := box36647_4_gram309_run0Rows.map Grid.ofRows
private theorem box36647_4_gram309_run0_eq : (box36647_4_gram308_left.bind (run row36647Orientation.signs 5 0x6542425142a621a5a265)) = box36647_4_gram309_run0 := by decide +kernel

private theorem box36647_4_gram309_run : box36647_4_gram308_left.bind (run row36647Orientation.signs 5 0x6542425142a621a5a265) = box36647_4_gram309_run0 :=
  box36647_4_gram309_run0_eq

def box36647_4_gram309 : Tree 11 := .close 5 0x6542425142a621a5a265
private theorem box36647_4_gram309_checked : box36647_4_gram309.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram308_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram309_run (by decide +kernel)

private def box36647_4_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram308_right.bind (run row36647Orientation.signs 8 0x427676947264647274624297769474624251429621a5a2657652))).map Grid.toRows)
private def box36647_4_gram310_run0 : Option (Grid 11) := box36647_4_gram310_run0Rows.map Grid.ofRows
private theorem box36647_4_gram310_run0_eq : (box36647_4_gram308_right.bind (run row36647Orientation.signs 8 0x427676947264647274624297769474624251429621a5a2657652)) = box36647_4_gram310_run0 := by decide +kernel

private def box36647_4_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram310_run0.bind (run row36647Orientation.signs 5 0x42767694726464727462))).map Grid.toRows)
private def box36647_4_gram310_run8 : Option (Grid 11) := box36647_4_gram310_run8Rows.map Grid.ofRows
private theorem box36647_4_gram310_run8_eq : (box36647_4_gram310_run0.bind (run row36647Orientation.signs 5 0x42767694726464727462)) = box36647_4_gram310_run8 := by decide +kernel

private theorem box36647_4_gram310_run : box36647_4_gram308_right.bind (run row36647Orientation.signs 13 0x427676947264647274624297769474624251429621a5a2657652) = box36647_4_gram310_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x427676947264647274624297769474624251429621a5a2657652 box36647_4_gram310_run0_eq (box36647_4_gram310_run8_eq)

def box36647_4_gram310 : Tree 11 := .close 13 0x427676947264647274624297769474624251429621a5a2657652
private theorem box36647_4_gram310_checked : box36647_4_gram310.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram308_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram310_run (by decide +kernel)

def box36647_4_gram308 : Tree 11 := .split 0 0x0 5 6 (145103347932143) box36647_4_gram309 box36647_4_gram310
private theorem box36647_4_gram308_checked : box36647_4_gram308.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram307_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram308_run box36647_4_gram308_left_eq box36647_4_gram308_right_eq box36647_4_gram309_checked box36647_4_gram310_checked

private def box36647_4_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram307_right.bind (run row36647Orientation.signs 7 0x5264647274627652764265424296))).map Grid.toRows)
private def box36647_4_gram311_run0 : Option (Grid 11) := box36647_4_gram311_run0Rows.map Grid.ofRows
private theorem box36647_4_gram311_run0_eq : (box36647_4_gram307_right.bind (run row36647Orientation.signs 7 0x5264647274627652764265424296)) = box36647_4_gram311_run0 := by decide +kernel

private theorem box36647_4_gram311_run : box36647_4_gram307_right.bind (run row36647Orientation.signs 7 0x5264647274627652764265424296) = box36647_4_gram311_run0 :=
  box36647_4_gram311_run0_eq

def box36647_4_gram311 : Tree 11 := .close 7 0x5264647274627652764265424296
private theorem box36647_4_gram311_checked : box36647_4_gram311.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram307_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram311_run (by decide +kernel)

def box36647_4_gram307 : Tree 11 := .split 1 0x4251 4 6 (-42575925275775) box36647_4_gram308 box36647_4_gram311
private theorem box36647_4_gram307_checked : box36647_4_gram307.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram303_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram307_run box36647_4_gram307_left_eq box36647_4_gram307_right_eq box36647_4_gram308_checked box36647_4_gram311_checked

def box36647_4_gram303 : Tree 11 := .split 2 0x92767652 4 5 (42575925275774) box36647_4_gram304 box36647_4_gram307
private theorem box36647_4_gram303_checked : box36647_4_gram303.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram289_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram303_run box36647_4_gram303_left_eq box36647_4_gram303_right_eq box36647_4_gram304_checked box36647_4_gram307_checked

def box36647_4_gram289 : Tree 11 := .split 0 0x0 5 6 (93839636603959) box36647_4_gram290 box36647_4_gram303
theorem box36647_4_gram289_checked : box36647_4_gram289.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram289_run box36647_4_gram289_left_eq box36647_4_gram289_right_eq box36647_4_gram290_checked box36647_4_gram303_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
