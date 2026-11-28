module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram632_right.bind (run row36647Orientation.signs 2 0x42977465))).map Grid.toRows)
private def box36647_15_gram676_run0 : Option (Grid 11) := box36647_15_gram676_run0Rows.map Grid.ofRows
private theorem box36647_15_gram676_run0_eq : (box36647_15_gram632_right.bind (run row36647Orientation.signs 2 0x42977465)) = box36647_15_gram676_run0 := by decide +kernel

private theorem box36647_15_gram676_run : box36647_15_gram632_right.bind (run row36647Orientation.signs 2 0x42977465) = box36647_15_gram676_run0 :=
  box36647_15_gram676_run0_eq

private def box36647_15_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram676_run0 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram676_left : Option (Grid 11) := box36647_15_gram676_leftRows.map Grid.ofRows
private theorem box36647_15_gram676_left_eq : splitChild? row36647Orientation.signs box36647_15_gram676_run0 0 0 4 5 (16915968338578) false = box36647_15_gram676_left := by decide +kernel

private def box36647_15_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram676_run0 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram676_right : Option (Grid 11) := box36647_15_gram676_rightRows.map Grid.ofRows
private theorem box36647_15_gram676_right_eq : splitChild? row36647Orientation.signs box36647_15_gram676_run0 0 0 4 5 (16915968338578) true = box36647_15_gram676_right := by decide +kernel

private def box36647_15_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram676_left.bind (run row36647Orientation.signs 8 0x32a1a3213176637232a13176635490416175537492545062605240513270215074969276427676a5437598545062a75260525061704185a682a6a26542657165659461949564915450626052a451745140515041))).map Grid.toRows)
private def box36647_15_gram677_run0 : Option (Grid 11) := box36647_15_gram677_run0Rows.map Grid.ofRows
private theorem box36647_15_gram677_run0_eq : (box36647_15_gram676_left.bind (run row36647Orientation.signs 8 0x32a1a3213176637232a13176635490416175537492545062605240513270215074969276427676a5437598545062a75260525061704185a682a6a26542657165659461949564915450626052a451745140515041)) = box36647_15_gram677_run0 := by decide +kernel

private def box36647_15_gram677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram677_run0.bind (run row36647Orientation.signs 8 0x32a1a3213176637232a13176635490416175537492545062605240513270215074969276427676a5437598545062a75260525061704185a682a6a2654265716565946194))).map Grid.toRows)
private def box36647_15_gram677_run8 : Option (Grid 11) := box36647_15_gram677_run8Rows.map Grid.ofRows
private theorem box36647_15_gram677_run8_eq : (box36647_15_gram677_run0.bind (run row36647Orientation.signs 8 0x32a1a3213176637232a13176635490416175537492545062605240513270215074969276427676a5437598545062a75260525061704185a682a6a2654265716565946194)) = box36647_15_gram677_run8 := by decide +kernel

private def box36647_15_gram677_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram677_run8.bind (run row36647Orientation.signs 8 0x32a1a3213176637232a13176635490416175537492545062605240513270215074969276427676a5437598545062a75260525061))).map Grid.toRows)
private def box36647_15_gram677_run16 : Option (Grid 11) := box36647_15_gram677_run16Rows.map Grid.ofRows
private theorem box36647_15_gram677_run16_eq : (box36647_15_gram677_run8.bind (run row36647Orientation.signs 8 0x32a1a3213176637232a13176635490416175537492545062605240513270215074969276427676a5437598545062a75260525061)) = box36647_15_gram677_run16 := by decide +kernel

private def box36647_15_gram677_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram677_run16.bind (run row36647Orientation.signs 8 0x32a1a3213176637232a13176635490416175537492545062605240513270215074969276))).map Grid.toRows)
private def box36647_15_gram677_run24 : Option (Grid 11) := box36647_15_gram677_run24Rows.map Grid.ofRows
private theorem box36647_15_gram677_run24_eq : (box36647_15_gram677_run16.bind (run row36647Orientation.signs 8 0x32a1a3213176637232a13176635490416175537492545062605240513270215074969276)) = box36647_15_gram677_run24 := by decide +kernel

private def box36647_15_gram677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram677_run24.bind (run row36647Orientation.signs 8 0x32a1a3213176637232a131766354904161755374))).map Grid.toRows)
private def box36647_15_gram677_run32 : Option (Grid 11) := box36647_15_gram677_run32Rows.map Grid.ofRows
private theorem box36647_15_gram677_run32_eq : (box36647_15_gram677_run24.bind (run row36647Orientation.signs 8 0x32a1a3213176637232a131766354904161755374)) = box36647_15_gram677_run32 := by decide +kernel

private def box36647_15_gram677_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram677_run32.bind (run row36647Orientation.signs 2 0x32a1a321))).map Grid.toRows)
private def box36647_15_gram677_run40 : Option (Grid 11) := box36647_15_gram677_run40Rows.map Grid.ofRows
private theorem box36647_15_gram677_run40_eq : (box36647_15_gram677_run32.bind (run row36647Orientation.signs 2 0x32a1a321)) = box36647_15_gram677_run40 := by decide +kernel

private theorem box36647_15_gram677_run : box36647_15_gram676_left.bind (run row36647Orientation.signs 42 0x32a1a3213176637232a13176635490416175537492545062605240513270215074969276427676a5437598545062a75260525061704185a682a6a26542657165659461949564915450626052a451745140515041) = box36647_15_gram677_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x32a1a3213176637232a13176635490416175537492545062605240513270215074969276427676a5437598545062a75260525061704185a682a6a26542657165659461949564915450626052a451745140515041 box36647_15_gram677_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x32a1a3213176637232a13176635490416175537492545062605240513270215074969276427676a5437598545062a75260525061704185a682a6a2654265716565946194 box36647_15_gram677_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x32a1a3213176637232a13176635490416175537492545062605240513270215074969276427676a5437598545062a75260525061 box36647_15_gram677_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x32a1a3213176637232a13176635490416175537492545062605240513270215074969276 box36647_15_gram677_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x32a1a3213176637232a131766354904161755374 box36647_15_gram677_run32_eq (box36647_15_gram677_run40_eq)))))

private def box36647_15_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram677_run40 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram677_left : Option (Grid 11) := box36647_15_gram677_leftRows.map Grid.ofRows
private theorem box36647_15_gram677_left_eq : splitChild? row36647Orientation.signs box36647_15_gram677_run40 0 0 4 6 (-188816934543098) false = box36647_15_gram677_left := by decide +kernel

private def box36647_15_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram677_run40 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram677_right : Option (Grid 11) := box36647_15_gram677_rightRows.map Grid.ofRows
private theorem box36647_15_gram677_right_eq : splitChild? row36647Orientation.signs box36647_15_gram677_run40 0 0 4 6 (-188816934543098) true = box36647_15_gram677_right := by decide +kernel

private def box36647_15_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram677_left.bind (run row36647Orientation.signs 8 0x941090a840a8a098a4759174a96498549054a083a472a0728072a062a7528742a3427041823082a943a885a6749686a5a49542958095a765a4657465a26542657165869465946194a96495647654))).map Grid.toRows)
private def box36647_15_gram678_run0 : Option (Grid 11) := box36647_15_gram678_run0Rows.map Grid.ofRows
private theorem box36647_15_gram678_run0_eq : (box36647_15_gram677_left.bind (run row36647Orientation.signs 8 0x941090a840a8a098a4759174a96498549054a083a472a0728072a062a7528742a3427041823082a943a885a6749686a5a49542958095a765a4657465a26542657165869465946194a96495647654)) = box36647_15_gram678_run0 := by decide +kernel

private def box36647_15_gram678_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram678_run0.bind (run row36647Orientation.signs 8 0x941090a840a8a098a4759174a96498549054a083a472a0728072a062a7528742a3427041823082a943a885a6749686a5a49542958095a765a4657465a265))).map Grid.toRows)
private def box36647_15_gram678_run8 : Option (Grid 11) := box36647_15_gram678_run8Rows.map Grid.ofRows
private theorem box36647_15_gram678_run8_eq : (box36647_15_gram678_run0.bind (run row36647Orientation.signs 8 0x941090a840a8a098a4759174a96498549054a083a472a0728072a062a7528742a3427041823082a943a885a6749686a5a49542958095a765a4657465a265)) = box36647_15_gram678_run8 := by decide +kernel

private def box36647_15_gram678_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram678_run8.bind (run row36647Orientation.signs 8 0x941090a840a8a098a4759174a96498549054a083a472a0728072a062a7528742a3427041823082a943a885a67496))).map Grid.toRows)
private def box36647_15_gram678_run16 : Option (Grid 11) := box36647_15_gram678_run16Rows.map Grid.ofRows
private theorem box36647_15_gram678_run16_eq : (box36647_15_gram678_run8.bind (run row36647Orientation.signs 8 0x941090a840a8a098a4759174a96498549054a083a472a0728072a062a7528742a3427041823082a943a885a67496)) = box36647_15_gram678_run16 := by decide +kernel

private def box36647_15_gram678_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram678_run16.bind (run row36647Orientation.signs 8 0x941090a840a8a098a4759174a96498549054a083a472a0728072a062a752))).map Grid.toRows)
private def box36647_15_gram678_run24 : Option (Grid 11) := box36647_15_gram678_run24Rows.map Grid.ofRows
private theorem box36647_15_gram678_run24_eq : (box36647_15_gram678_run16.bind (run row36647Orientation.signs 8 0x941090a840a8a098a4759174a96498549054a083a472a0728072a062a752)) = box36647_15_gram678_run24 := by decide +kernel

private def box36647_15_gram678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram678_run24.bind (run row36647Orientation.signs 7 0x941090a840a8a098a4759174a964))).map Grid.toRows)
private def box36647_15_gram678_run32 : Option (Grid 11) := box36647_15_gram678_run32Rows.map Grid.ofRows
private theorem box36647_15_gram678_run32_eq : (box36647_15_gram678_run24.bind (run row36647Orientation.signs 7 0x941090a840a8a098a4759174a964)) = box36647_15_gram678_run32 := by decide +kernel

private theorem box36647_15_gram678_run : box36647_15_gram677_left.bind (run row36647Orientation.signs 39 0x941090a840a8a098a4759174a96498549054a083a472a0728072a062a7528742a3427041823082a943a885a6749686a5a49542958095a765a4657465a26542657165869465946194a96495647654) = box36647_15_gram678_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x941090a840a8a098a4759174a96498549054a083a472a0728072a062a7528742a3427041823082a943a885a6749686a5a49542958095a765a4657465a26542657165869465946194a96495647654 box36647_15_gram678_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x941090a840a8a098a4759174a96498549054a083a472a0728072a062a7528742a3427041823082a943a885a6749686a5a49542958095a765a4657465a265 box36647_15_gram678_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x941090a840a8a098a4759174a96498549054a083a472a0728072a062a7528742a3427041823082a943a885a67496 box36647_15_gram678_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x941090a840a8a098a4759174a96498549054a083a472a0728072a062a752 box36647_15_gram678_run24_eq (box36647_15_gram678_run32_eq))))

def box36647_15_gram678 : Tree 11 := .close 39 0x941090a840a8a098a4759174a96498549054a083a472a0728072a062a7528742a3427041823082a943a885a6749686a5a49542958095a765a4657465a26542657165869465946194a96495647654
private theorem box36647_15_gram678_checked : box36647_15_gram678.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram677_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram678_run (by decide +kernel)

private def box36647_15_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram677_right.bind (run row36647Orientation.signs 8 0x92a8317663546372534232a18230317663544382534232a18230429631766354534232a192a8317643826372823082a998548072874232a1706185a982a942963176a9646354a46553749254823043a842962176a4956194a9649254915460525061a4958095a9649564))).map Grid.toRows)
private def box36647_15_gram679_run0 : Option (Grid 11) := box36647_15_gram679_run0Rows.map Grid.ofRows
private theorem box36647_15_gram679_run0_eq : (box36647_15_gram677_right.bind (run row36647Orientation.signs 8 0x92a8317663546372534232a18230317663544382534232a18230429631766354534232a192a8317643826372823082a998548072874232a1706185a982a942963176a9646354a46553749254823043a842962176a4956194a9649254915460525061a4958095a9649564)) = box36647_15_gram679_run0 := by decide +kernel

private def box36647_15_gram679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram679_run0.bind (run row36647Orientation.signs 8 0x92a8317663546372534232a18230317663544382534232a18230429631766354534232a192a8317643826372823082a998548072874232a1706185a982a942963176a9646354a46553749254823043a842962176a4956194a964))).map Grid.toRows)
private def box36647_15_gram679_run8 : Option (Grid 11) := box36647_15_gram679_run8Rows.map Grid.ofRows
private theorem box36647_15_gram679_run8_eq : (box36647_15_gram679_run0.bind (run row36647Orientation.signs 8 0x92a8317663546372534232a18230317663544382534232a18230429631766354534232a192a8317643826372823082a998548072874232a1706185a982a942963176a9646354a46553749254823043a842962176a4956194a964)) = box36647_15_gram679_run8 := by decide +kernel

private def box36647_15_gram679_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram679_run8.bind (run row36647Orientation.signs 8 0x92a8317663546372534232a18230317663544382534232a18230429631766354534232a192a8317643826372823082a998548072874232a1706185a982a942963176a9646354a4655374))).map Grid.toRows)
private def box36647_15_gram679_run16 : Option (Grid 11) := box36647_15_gram679_run16Rows.map Grid.ofRows
private theorem box36647_15_gram679_run16_eq : (box36647_15_gram679_run8.bind (run row36647Orientation.signs 8 0x92a8317663546372534232a18230317663544382534232a18230429631766354534232a192a8317643826372823082a998548072874232a1706185a982a942963176a9646354a4655374)) = box36647_15_gram679_run16 := by decide +kernel

private def box36647_15_gram679_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram679_run16.bind (run row36647Orientation.signs 8 0x92a8317663546372534232a18230317663544382534232a18230429631766354534232a192a8317643826372823082a998548072874232a17061))).map Grid.toRows)
private def box36647_15_gram679_run24 : Option (Grid 11) := box36647_15_gram679_run24Rows.map Grid.ofRows
private theorem box36647_15_gram679_run24_eq : (box36647_15_gram679_run16.bind (run row36647Orientation.signs 8 0x92a8317663546372534232a18230317663544382534232a18230429631766354534232a192a8317643826372823082a998548072874232a17061)) = box36647_15_gram679_run24 := by decide +kernel

private def box36647_15_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram679_run24.bind (run row36647Orientation.signs 8 0x92a8317663546372534232a18230317663544382534232a18230429631766354534232a192a831764382))).map Grid.toRows)
private def box36647_15_gram679_run32 : Option (Grid 11) := box36647_15_gram679_run32Rows.map Grid.ofRows
private theorem box36647_15_gram679_run32_eq : (box36647_15_gram679_run24.bind (run row36647Orientation.signs 8 0x92a8317663546372534232a18230317663544382534232a18230429631766354534232a192a831764382)) = box36647_15_gram679_run32 := by decide +kernel

private def box36647_15_gram679_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram679_run32.bind (run row36647Orientation.signs 8 0x92a8317663546372534232a18230317663544382534232a18230))).map Grid.toRows)
private def box36647_15_gram679_run40 : Option (Grid 11) := box36647_15_gram679_run40Rows.map Grid.ofRows
private theorem box36647_15_gram679_run40_eq : (box36647_15_gram679_run32.bind (run row36647Orientation.signs 8 0x92a8317663546372534232a18230317663544382534232a18230)) = box36647_15_gram679_run40 := by decide +kernel

private def box36647_15_gram679_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram679_run40.bind (run row36647Orientation.signs 5 0x92a83176635463725342))).map Grid.toRows)
private def box36647_15_gram679_run48 : Option (Grid 11) := box36647_15_gram679_run48Rows.map Grid.ofRows
private theorem box36647_15_gram679_run48_eq : (box36647_15_gram679_run40.bind (run row36647Orientation.signs 5 0x92a83176635463725342)) = box36647_15_gram679_run48 := by decide +kernel

private theorem box36647_15_gram679_run : box36647_15_gram677_right.bind (run row36647Orientation.signs 53 0x92a8317663546372534232a18230317663544382534232a18230429631766354534232a192a8317643826372823082a998548072874232a1706185a982a942963176a9646354a46553749254823043a842962176a4956194a9649254915460525061a4958095a9649564) = box36647_15_gram679_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x92a8317663546372534232a18230317663544382534232a18230429631766354534232a192a8317643826372823082a998548072874232a1706185a982a942963176a9646354a46553749254823043a842962176a4956194a9649254915460525061a4958095a9649564 box36647_15_gram679_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x92a8317663546372534232a18230317663544382534232a18230429631766354534232a192a8317643826372823082a998548072874232a1706185a982a942963176a9646354a46553749254823043a842962176a4956194a964 box36647_15_gram679_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x92a8317663546372534232a18230317663544382534232a18230429631766354534232a192a8317643826372823082a998548072874232a1706185a982a942963176a9646354a4655374 box36647_15_gram679_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x92a8317663546372534232a18230317663544382534232a18230429631766354534232a192a8317643826372823082a998548072874232a17061 box36647_15_gram679_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x92a8317663546372534232a18230317663544382534232a18230429631766354534232a192a831764382 box36647_15_gram679_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x92a8317663546372534232a18230317663544382534232a18230 box36647_15_gram679_run40_eq (box36647_15_gram679_run48_eq))))))

private def box36647_15_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram679_run48 0 0 5 6 (184487500184068) false).map Grid.toRows)
private def box36647_15_gram679_left : Option (Grid 11) := box36647_15_gram679_leftRows.map Grid.ofRows
private theorem box36647_15_gram679_left_eq : splitChild? row36647Orientation.signs box36647_15_gram679_run48 0 0 5 6 (184487500184068) false = box36647_15_gram679_left := by decide +kernel

private def box36647_15_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram679_run48 0 0 5 6 (184487500184068) true).map Grid.toRows)
private def box36647_15_gram679_right : Option (Grid 11) := box36647_15_gram679_rightRows.map Grid.ofRows
private theorem box36647_15_gram679_right_eq : splitChild? row36647Orientation.signs box36647_15_gram679_run48 0 0 5 6 (184487500184068) true = box36647_15_gram679_right := by decide +kernel

private def box36647_15_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram679_left.bind (run row36647Orientation.signs 8 0x85a4859498a2a982a482a942823082a992a842a84296927672a5a765a465a265426532a18230))).map Grid.toRows)
private def box36647_15_gram680_run0 : Option (Grid 11) := box36647_15_gram680_run0Rows.map Grid.ofRows
private theorem box36647_15_gram680_run0_eq : (box36647_15_gram679_left.bind (run row36647Orientation.signs 8 0x85a4859498a2a982a482a942823082a992a842a84296927672a5a765a465a265426532a18230)) = box36647_15_gram680_run0 := by decide +kernel

private def box36647_15_gram680_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram680_run0.bind (run row36647Orientation.signs 8 0x85a4859498a2a982a482a942823082a992a842a84296))).map Grid.toRows)
private def box36647_15_gram680_run8 : Option (Grid 11) := box36647_15_gram680_run8Rows.map Grid.ofRows
private theorem box36647_15_gram680_run8_eq : (box36647_15_gram680_run0.bind (run row36647Orientation.signs 8 0x85a4859498a2a982a482a942823082a992a842a84296)) = box36647_15_gram680_run8 := by decide +kernel

private def box36647_15_gram680_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram680_run8.bind (run row36647Orientation.signs 3 0x85a4859498a2))).map Grid.toRows)
private def box36647_15_gram680_run16 : Option (Grid 11) := box36647_15_gram680_run16Rows.map Grid.ofRows
private theorem box36647_15_gram680_run16_eq : (box36647_15_gram680_run8.bind (run row36647Orientation.signs 3 0x85a4859498a2)) = box36647_15_gram680_run16 := by decide +kernel

private theorem box36647_15_gram680_run : box36647_15_gram679_left.bind (run row36647Orientation.signs 19 0x85a4859498a2a982a482a942823082a992a842a84296927672a5a765a465a265426532a18230) = box36647_15_gram680_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x85a4859498a2a982a482a942823082a992a842a84296927672a5a765a465a265426532a18230 box36647_15_gram680_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x85a4859498a2a982a482a942823082a992a842a84296 box36647_15_gram680_run8_eq (box36647_15_gram680_run16_eq))

def box36647_15_gram680 : Tree 11 := .close 19 0x85a4859498a2a982a482a942823082a992a842a84296927672a5a765a465a265426532a18230
private theorem box36647_15_gram680_checked : box36647_15_gram680.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram679_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram680_run (by decide +kernel)

private def box36647_15_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram679_right.bind (run row36647Orientation.signs 8 0x7082807287427041821082a992a842a881a674964296927676a572a5a1756175a7657465a265716581548072))).map Grid.toRows)
private def box36647_15_gram681_run0 : Option (Grid 11) := box36647_15_gram681_run0Rows.map Grid.ofRows
private theorem box36647_15_gram681_run0_eq : (box36647_15_gram679_right.bind (run row36647Orientation.signs 8 0x7082807287427041821082a992a842a881a674964296927676a572a5a1756175a7657465a265716581548072)) = box36647_15_gram681_run0 := by decide +kernel

private def box36647_15_gram681_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram681_run0.bind (run row36647Orientation.signs 8 0x7082807287427041821082a992a842a881a674964296927676a572a5))).map Grid.toRows)
private def box36647_15_gram681_run8 : Option (Grid 11) := box36647_15_gram681_run8Rows.map Grid.ofRows
private theorem box36647_15_gram681_run8_eq : (box36647_15_gram681_run0.bind (run row36647Orientation.signs 8 0x7082807287427041821082a992a842a881a674964296927676a572a5)) = box36647_15_gram681_run8 := by decide +kernel

private def box36647_15_gram681_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram681_run8.bind (run row36647Orientation.signs 6 0x7082807287427041821082a9))).map Grid.toRows)
private def box36647_15_gram681_run16 : Option (Grid 11) := box36647_15_gram681_run16Rows.map Grid.ofRows
private theorem box36647_15_gram681_run16_eq : (box36647_15_gram681_run8.bind (run row36647Orientation.signs 6 0x7082807287427041821082a9)) = box36647_15_gram681_run16 := by decide +kernel

private theorem box36647_15_gram681_run : box36647_15_gram679_right.bind (run row36647Orientation.signs 22 0x7082807287427041821082a992a842a881a674964296927676a572a5a1756175a7657465a265716581548072) = box36647_15_gram681_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x7082807287427041821082a992a842a881a674964296927676a572a5a1756175a7657465a265716581548072 box36647_15_gram681_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x7082807287427041821082a992a842a881a674964296927676a572a5 box36647_15_gram681_run8_eq (box36647_15_gram681_run16_eq))

def box36647_15_gram681 : Tree 11 := .close 22 0x7082807287427041821082a992a842a881a674964296927676a572a5a1756175a7657465a265716581548072
private theorem box36647_15_gram681_checked : box36647_15_gram681.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram679_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram681_run (by decide +kernel)

def box36647_15_gram679 : Tree 11 := .split 53 0x92a8317663546372534232a18230317663544382534232a18230429631766354534232a192a8317643826372823082a998548072874232a1706185a982a942963176a9646354a46553749254823043a842962176a4956194a9649254915460525061a4958095a9649564 5 6 (184487500184068) box36647_15_gram680 box36647_15_gram681
private theorem box36647_15_gram679_checked : box36647_15_gram679.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram677_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram679_run box36647_15_gram679_left_eq box36647_15_gram679_right_eq box36647_15_gram680_checked box36647_15_gram681_checked

def box36647_15_gram677 : Tree 11 := .split 42 0x32a1a3213176637232a13176635490416175537492545062605240513270215074969276427676a5437598545062a75260525061704185a682a6a26542657165659461949564915450626052a451745140515041 4 6 (-188816934543098) box36647_15_gram678 box36647_15_gram679
private theorem box36647_15_gram677_checked : box36647_15_gram677.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram676_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram677_run box36647_15_gram677_left_eq box36647_15_gram677_right_eq box36647_15_gram678_checked box36647_15_gram679_checked

private def box36647_15_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram676_right.bind (run row36647Orientation.signs 8 0x5062605250619051405185a6749686a576a54375a1756194a9649154a0625062a7526052506185a682a66175a7657465a2654265716565946194956486549154))).map Grid.toRows)
private def box36647_15_gram682_run0 : Option (Grid 11) := box36647_15_gram682_run0Rows.map Grid.ofRows
private theorem box36647_15_gram682_run0_eq : (box36647_15_gram676_right.bind (run row36647Orientation.signs 8 0x5062605250619051405185a6749686a576a54375a1756194a9649154a0625062a7526052506185a682a66175a7657465a2654265716565946194956486549154)) = box36647_15_gram682_run0 := by decide +kernel

private def box36647_15_gram682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram682_run0.bind (run row36647Orientation.signs 8 0x5062605250619051405185a6749686a576a54375a1756194a9649154a0625062a7526052506185a682a66175a7657465))).map Grid.toRows)
private def box36647_15_gram682_run8 : Option (Grid 11) := box36647_15_gram682_run8Rows.map Grid.ofRows
private theorem box36647_15_gram682_run8_eq : (box36647_15_gram682_run0.bind (run row36647Orientation.signs 8 0x5062605250619051405185a6749686a576a54375a1756194a9649154a0625062a7526052506185a682a66175a7657465)) = box36647_15_gram682_run8 := by decide +kernel

private def box36647_15_gram682_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram682_run8.bind (run row36647Orientation.signs 8 0x5062605250619051405185a6749686a576a54375a1756194a9649154a0625062))).map Grid.toRows)
private def box36647_15_gram682_run16 : Option (Grid 11) := box36647_15_gram682_run16Rows.map Grid.ofRows
private theorem box36647_15_gram682_run16_eq : (box36647_15_gram682_run8.bind (run row36647Orientation.signs 8 0x5062605250619051405185a6749686a576a54375a1756194a9649154a0625062)) = box36647_15_gram682_run16 := by decide +kernel

private def box36647_15_gram682_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram682_run16.bind (run row36647Orientation.signs 8 0x5062605250619051405185a6749686a5))).map Grid.toRows)
private def box36647_15_gram682_run24 : Option (Grid 11) := box36647_15_gram682_run24Rows.map Grid.ofRows
private theorem box36647_15_gram682_run24_eq : (box36647_15_gram682_run16.bind (run row36647Orientation.signs 8 0x5062605250619051405185a6749686a5)) = box36647_15_gram682_run24 := by decide +kernel

private theorem box36647_15_gram682_run : box36647_15_gram676_right.bind (run row36647Orientation.signs 32 0x5062605250619051405185a6749686a576a54375a1756194a9649154a0625062a7526052506185a682a66175a7657465a2654265716565946194956486549154) = box36647_15_gram682_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x5062605250619051405185a6749686a576a54375a1756194a9649154a0625062a7526052506185a682a66175a7657465a2654265716565946194956486549154 box36647_15_gram682_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x5062605250619051405185a6749686a576a54375a1756194a9649154a0625062a7526052506185a682a66175a7657465 box36647_15_gram682_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x5062605250619051405185a6749686a576a54375a1756194a9649154a0625062 box36647_15_gram682_run16_eq (box36647_15_gram682_run24_eq)))

private def box36647_15_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram682_run24 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram682_left : Option (Grid 11) := box36647_15_gram682_leftRows.map Grid.ofRows
private theorem box36647_15_gram682_left_eq : splitChild? row36647Orientation.signs box36647_15_gram682_run24 0 0 4 6 (-188816934543098) false = box36647_15_gram682_left := by decide +kernel

private def box36647_15_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram682_run24 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram682_right : Option (Grid 11) := box36647_15_gram682_rightRows.map Grid.ofRows
private theorem box36647_15_gram682_right_eq : splitChild? row36647Orientation.signs box36647_15_gram682_run24 0 0 4 6 (-188816934543098) true = box36647_15_gram682_right := by decide +kernel

private def box36647_15_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram682_left.bind (run row36647Orientation.signs 4 0x6497749674657654))).map Grid.toRows)
private def box36647_15_gram683_run0 : Option (Grid 11) := box36647_15_gram683_run0Rows.map Grid.ofRows
private theorem box36647_15_gram683_run0_eq : (box36647_15_gram682_left.bind (run row36647Orientation.signs 4 0x6497749674657654)) = box36647_15_gram683_run0 := by decide +kernel

private theorem box36647_15_gram683_run : box36647_15_gram682_left.bind (run row36647Orientation.signs 4 0x6497749674657654) = box36647_15_gram683_run0 :=
  box36647_15_gram683_run0_eq

def box36647_15_gram683 : Tree 11 := .close 4 0x6497749674657654
private theorem box36647_15_gram683_checked : box36647_15_gram683.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram682_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram683_run (by decide +kernel)

private def box36647_15_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram682_right.bind (run row36647Orientation.signs 8 0x21a02180a120812082a9a098819590859854a08380728742a3427041823085a982a943a87496a49576949854a34232a1a961a36140519041327085a97496429631762195716576946194635492549154a961905170417496427621768095a46576946194537495649854))).map Grid.toRows)
private def box36647_15_gram684_run0 : Option (Grid 11) := box36647_15_gram684_run0Rows.map Grid.ofRows
private theorem box36647_15_gram684_run0_eq : (box36647_15_gram682_right.bind (run row36647Orientation.signs 8 0x21a02180a120812082a9a098819590859854a08380728742a3427041823085a982a943a87496a49576949854a34232a1a961a36140519041327085a97496429631762195716576946194635492549154a961905170417496427621768095a46576946194537495649854)) = box36647_15_gram684_run0 := by decide +kernel

private def box36647_15_gram684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram684_run0.bind (run row36647Orientation.signs 8 0x21a02180a120812082a9a098819590859854a08380728742a3427041823085a982a943a87496a49576949854a34232a1a961a36140519041327085a97496429631762195716576946194635492549154a9619051704174964276))).map Grid.toRows)
private def box36647_15_gram684_run8 : Option (Grid 11) := box36647_15_gram684_run8Rows.map Grid.ofRows
private theorem box36647_15_gram684_run8_eq : (box36647_15_gram684_run0.bind (run row36647Orientation.signs 8 0x21a02180a120812082a9a098819590859854a08380728742a3427041823085a982a943a87496a49576949854a34232a1a961a36140519041327085a97496429631762195716576946194635492549154a9619051704174964276)) = box36647_15_gram684_run8 := by decide +kernel

private def box36647_15_gram684_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram684_run8.bind (run row36647Orientation.signs 8 0x21a02180a120812082a9a098819590859854a08380728742a3427041823085a982a943a87496a49576949854a34232a1a961a36140519041327085a97496429631762195716576946194))).map Grid.toRows)
private def box36647_15_gram684_run16 : Option (Grid 11) := box36647_15_gram684_run16Rows.map Grid.ofRows
private theorem box36647_15_gram684_run16_eq : (box36647_15_gram684_run8.bind (run row36647Orientation.signs 8 0x21a02180a120812082a9a098819590859854a08380728742a3427041823085a982a943a87496a49576949854a34232a1a961a36140519041327085a97496429631762195716576946194)) = box36647_15_gram684_run16 := by decide +kernel

private def box36647_15_gram684_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram684_run16.bind (run row36647Orientation.signs 8 0x21a02180a120812082a9a098819590859854a08380728742a3427041823085a982a943a87496a49576949854a34232a1a961a361405190413270))).map Grid.toRows)
private def box36647_15_gram684_run24 : Option (Grid 11) := box36647_15_gram684_run24Rows.map Grid.ofRows
private theorem box36647_15_gram684_run24_eq : (box36647_15_gram684_run16.bind (run row36647Orientation.signs 8 0x21a02180a120812082a9a098819590859854a08380728742a3427041823085a982a943a87496a49576949854a34232a1a961a361405190413270)) = box36647_15_gram684_run24 := by decide +kernel

private def box36647_15_gram684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram684_run24.bind (run row36647Orientation.signs 8 0x21a02180a120812082a9a098819590859854a08380728742a3427041823085a982a943a87496a4957694))).map Grid.toRows)
private def box36647_15_gram684_run32 : Option (Grid 11) := box36647_15_gram684_run32Rows.map Grid.ofRows
private theorem box36647_15_gram684_run32_eq : (box36647_15_gram684_run24.bind (run row36647Orientation.signs 8 0x21a02180a120812082a9a098819590859854a08380728742a3427041823085a982a943a87496a4957694)) = box36647_15_gram684_run32 := by decide +kernel

private def box36647_15_gram684_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram684_run32.bind (run row36647Orientation.signs 8 0x21a02180a120812082a9a098819590859854a08380728742a342))).map Grid.toRows)
private def box36647_15_gram684_run40 : Option (Grid 11) := box36647_15_gram684_run40Rows.map Grid.ofRows
private theorem box36647_15_gram684_run40_eq : (box36647_15_gram684_run32.bind (run row36647Orientation.signs 8 0x21a02180a120812082a9a098819590859854a08380728742a342)) = box36647_15_gram684_run40 := by decide +kernel

private def box36647_15_gram684_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram684_run40.bind (run row36647Orientation.signs 5 0x21a02180a120812082a9))).map Grid.toRows)
private def box36647_15_gram684_run48 : Option (Grid 11) := box36647_15_gram684_run48Rows.map Grid.ofRows
private theorem box36647_15_gram684_run48_eq : (box36647_15_gram684_run40.bind (run row36647Orientation.signs 5 0x21a02180a120812082a9)) = box36647_15_gram684_run48 := by decide +kernel

private theorem box36647_15_gram684_run : box36647_15_gram682_right.bind (run row36647Orientation.signs 53 0x21a02180a120812082a9a098819590859854a08380728742a3427041823085a982a943a87496a49576949854a34232a1a961a36140519041327085a97496429631762195716576946194635492549154a961905170417496427621768095a46576946194537495649854) = box36647_15_gram684_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x21a02180a120812082a9a098819590859854a08380728742a3427041823085a982a943a87496a49576949854a34232a1a961a36140519041327085a97496429631762195716576946194635492549154a961905170417496427621768095a46576946194537495649854 box36647_15_gram684_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x21a02180a120812082a9a098819590859854a08380728742a3427041823085a982a943a87496a49576949854a34232a1a961a36140519041327085a97496429631762195716576946194635492549154a9619051704174964276 box36647_15_gram684_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x21a02180a120812082a9a098819590859854a08380728742a3427041823085a982a943a87496a49576949854a34232a1a961a36140519041327085a97496429631762195716576946194 box36647_15_gram684_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x21a02180a120812082a9a098819590859854a08380728742a3427041823085a982a943a87496a49576949854a34232a1a961a361405190413270 box36647_15_gram684_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x21a02180a120812082a9a098819590859854a08380728742a3427041823085a982a943a87496a4957694 box36647_15_gram684_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x21a02180a120812082a9a098819590859854a08380728742a342 box36647_15_gram684_run40_eq (box36647_15_gram684_run48_eq))))))

def box36647_15_gram684 : Tree 11 := .close 53 0x21a02180a120812082a9a098819590859854a08380728742a3427041823085a982a943a87496a49576949854a34232a1a961a36140519041327085a97496429631762195716576946194635492549154a961905170417496427621768095a46576946194537495649854
private theorem box36647_15_gram684_checked : box36647_15_gram684.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram682_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram684_run (by decide +kernel)

def box36647_15_gram682 : Tree 11 := .split 32 0x5062605250619051405185a6749686a576a54375a1756194a9649154a0625062a7526052506185a682a66175a7657465a2654265716565946194956486549154 4 6 (-188816934543098) box36647_15_gram683 box36647_15_gram684
private theorem box36647_15_gram682_checked : box36647_15_gram682.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram676_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram682_run box36647_15_gram682_left_eq box36647_15_gram682_right_eq box36647_15_gram683_checked box36647_15_gram684_checked

def box36647_15_gram676 : Tree 11 := .split 2 0x42977465 4 5 (16915968338578) box36647_15_gram677 box36647_15_gram682
theorem box36647_15_gram676_checked : box36647_15_gram676.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram632_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram676_run box36647_15_gram676_left_eq box36647_15_gram676_right_eq box36647_15_gram677_checked box36647_15_gram682_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
