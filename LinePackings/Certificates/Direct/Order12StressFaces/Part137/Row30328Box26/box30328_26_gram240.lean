module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram214_right.bind (run row30328Orientation.signs 8 0x71a5a072a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram240_run0 : Option (Grid 12) := box30328_26_gram240_run0Rows.map Grid.ofRows
private theorem box30328_26_gram240_run0_eq : (box30328_26_gram214_right.bind (run row30328Orientation.signs 8 0x71a5a072a051712072b5a1b5b2a5ba75)) = box30328_26_gram240_run0 := by decide +kernel

private theorem box30328_26_gram240_run : box30328_26_gram214_right.bind (run row30328Orientation.signs 8 0x71a5a072a051712072b5a1b5b2a5ba75) = box30328_26_gram240_run0 :=
  box30328_26_gram240_run0_eq

private def box30328_26_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram240_run0 0 0 0 5 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram240_left : Option (Grid 12) := box30328_26_gram240_leftRows.map Grid.ofRows
private theorem box30328_26_gram240_left_eq : splitChild? row30328Orientation.signs box30328_26_gram240_run0 0 0 0 5 (129547090978453) false = box30328_26_gram240_left := by decide +kernel

private def box30328_26_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram240_run0 0 0 0 5 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram240_right : Option (Grid 12) := box30328_26_gram240_rightRows.map Grid.ofRows
private theorem box30328_26_gram240_right_eq : splitChild? row30328Orientation.signs box30328_26_gram240_run0 0 0 0 5 (129547090978453) true = box30328_26_gram240_right := by decide +kernel

private def box30328_26_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram240_left.bind (run row30328Orientation.signs 32 0x532053763276768563857285657353828672873276328532653263b8827686728762873282b686538253637286508230532032108073317053b731b7876565b0b3a06572a372a0726072b071a051327071207210b0a772b571a5a172b052b271712072102150))).map Grid.toRows)
private def box30328_26_gram241_run0 : Option (Grid 12) := box30328_26_gram241_run0Rows.map Grid.ofRows
private theorem box30328_26_gram241_run0_eq : (box30328_26_gram240_left.bind (run row30328Orientation.signs 32 0x532053763276768563857285657353828672873276328532653263b8827686728762873282b686538253637286508230532032108073317053b731b7876565b0b3a06572a372a0726072b071a051327071207210b0a772b571a5a172b052b271712072102150)) = box30328_26_gram241_run0 := by decide +kernel

private def box30328_26_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram241_run0.bind (run row30328Orientation.signs 19 0x532053763276768563857285657353828672873276328532653263b8827686728762873282b6))).map Grid.toRows)
private def box30328_26_gram241_run32 : Option (Grid 12) := box30328_26_gram241_run32Rows.map Grid.ofRows
private theorem box30328_26_gram241_run32_eq : (box30328_26_gram241_run0.bind (run row30328Orientation.signs 19 0x532053763276768563857285657353828672873276328532653263b8827686728762873282b6)) = box30328_26_gram241_run32 := by decide +kernel

private theorem box30328_26_gram241_run : box30328_26_gram240_left.bind (run row30328Orientation.signs 51 0x532053763276768563857285657353828672873276328532653263b8827686728762873282b686538253637286508230532032108073317053b731b7876565b0b3a06572a372a0726072b071a051327071207210b0a772b571a5a172b052b271712072102150) = box30328_26_gram241_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x532053763276768563857285657353828672873276328532653263b8827686728762873282b686538253637286508230532032108073317053b731b7876565b0b3a06572a372a0726072b071a051327071207210b0a772b571a5a172b052b271712072102150 box30328_26_gram241_run0_eq (box30328_26_gram241_run32_eq)

def box30328_26_gram241 : Tree 12 := .close 51 0x532053763276768563857285657353828672873276328532653263b8827686728762873282b686538253637286508230532032108073317053b731b7876565b0b3a06572a372a0726072b071a051327071207210b0a772b571a5a172b052b271712072102150
private theorem box30328_26_gram241_checked : box30328_26_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram240_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram241_run (by decide +kernel)

private def box30328_26_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram240_right.bind (run row30328Orientation.signs 30 0x317271b065a0b3a072a032a0a372a0726072b071a051327071203120721072b571a5a172b052b27171b0721072b571a5b0a5a172b052b27172a02150))).map Grid.toRows)
private def box30328_26_gram242_run0 : Option (Grid 12) := box30328_26_gram242_run0Rows.map Grid.ofRows
private theorem box30328_26_gram242_run0_eq : (box30328_26_gram240_right.bind (run row30328Orientation.signs 30 0x317271b065a0b3a072a032a0a372a0726072b071a051327071203120721072b571a5a172b052b27171b0721072b571a5b0a5a172b052b27172a02150)) = box30328_26_gram242_run0 := by decide +kernel

private theorem box30328_26_gram242_run : box30328_26_gram240_right.bind (run row30328Orientation.signs 30 0x317271b065a0b3a072a032a0a372a0726072b071a051327071203120721072b571a5a172b052b27171b0721072b571a5b0a5a172b052b27172a02150) = box30328_26_gram242_run0 :=
  box30328_26_gram242_run0_eq

private def box30328_26_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram242_run0 0 0 0 7 (84273847033508) false).map Grid.toRows)
private def box30328_26_gram242_left : Option (Grid 12) := box30328_26_gram242_leftRows.map Grid.ofRows
private theorem box30328_26_gram242_left_eq : splitChild? row30328Orientation.signs box30328_26_gram242_run0 0 0 0 7 (84273847033508) false = box30328_26_gram242_left := by decide +kernel

private def box30328_26_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram242_run0 0 0 0 7 (84273847033508) true).map Grid.toRows)
private def box30328_26_gram242_right : Option (Grid 12) := box30328_26_gram242_rightRows.map Grid.ofRows
private theorem box30328_26_gram242_right_eq : splitChild? row30328Orientation.signs box30328_26_gram242_run0 0 0 0 7 (84273847033508) true = box30328_26_gram242_right := by decide +kernel

private def box30328_26_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram242_left.bind (run row30328Orientation.signs 32 0x918498729172873297a0813081b782b680b692a6876582a36583a8538653a25390a2a672a3726372a07260726052a6b076b065b071b072a05310321092a6a8b582b5a672a0726072b271b071a6b0ba70a270b170317071207210))).map Grid.toRows)
private def box30328_26_gram243_run0 : Option (Grid 12) := box30328_26_gram243_run0Rows.map Grid.ofRows
private theorem box30328_26_gram243_run0_eq : (box30328_26_gram242_left.bind (run row30328Orientation.signs 32 0x918498729172873297a0813081b782b680b692a6876582a36583a8538653a25390a2a672a3726372a07260726052a6b076b065b071b072a05310321092a6a8b582b5a672a0726072b271b071a6b0ba70a270b170317071207210)) = box30328_26_gram243_run0 := by decide +kernel

private def box30328_26_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram243_run0.bind (run row30328Orientation.signs 13 0x918498729172873297a0813081b782b680b692a6876582a36583))).map Grid.toRows)
private def box30328_26_gram243_run32 : Option (Grid 12) := box30328_26_gram243_run32Rows.map Grid.ofRows
private theorem box30328_26_gram243_run32_eq : (box30328_26_gram243_run0.bind (run row30328Orientation.signs 13 0x918498729172873297a0813081b782b680b692a6876582a36583)) = box30328_26_gram243_run32 := by decide +kernel

private theorem box30328_26_gram243_run : box30328_26_gram242_left.bind (run row30328Orientation.signs 45 0x918498729172873297a0813081b782b680b692a6876582a36583a8538653a25390a2a672a3726372a07260726052a6b076b065b071b072a05310321092a6a8b582b5a672a0726072b271b071a6b0ba70a270b170317071207210) = box30328_26_gram243_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x918498729172873297a0813081b782b680b692a6876582a36583a8538653a25390a2a672a3726372a07260726052a6b076b065b071b072a05310321092a6a8b582b5a672a0726072b271b071a6b0ba70a270b170317071207210 box30328_26_gram243_run0_eq (box30328_26_gram243_run32_eq)

def box30328_26_gram243 : Tree 12 := .close 45 0x918498729172873297a0813081b782b680b692a6876582a36583a8538653a25390a2a672a3726372a07260726052a6b076b065b071b072a05310321092a6a8b582b5a672a0726072b271b071a6b0ba70a270b170317071207210
private theorem box30328_26_gram243_checked : box30328_26_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram242_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram243_run (by decide +kernel)

private def box30328_26_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram242_right.bind (run row30328Orientation.signs 32 0x8320827632767685638572856583807386538253538263728052873276328532653263b8827687656583538286728732653263b882b6865386a0b2a063b886738052873272a063b8825365b086a082a3a853a672a3726372a072607272a0a8b7827380738753a253a37253103210b3703170))).map Grid.toRows)
private def box30328_26_gram244_run0 : Option (Grid 12) := box30328_26_gram244_run0Rows.map Grid.ofRows
private theorem box30328_26_gram244_run0_eq : (box30328_26_gram242_right.bind (run row30328Orientation.signs 32 0x8320827632767685638572856583807386538253538263728052873276328532653263b8827687656583538286728732653263b882b6865386a0b2a063b886738052873272a063b8825365b086a082a3a853a672a3726372a072607272a0a8b7827380738753a253a37253103210b3703170)) = box30328_26_gram244_run0 := by decide +kernel

private def box30328_26_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram244_run0.bind (run row30328Orientation.signs 25 0x8320827632767685638572856583807386538253538263728052873276328532653263b88276876565835382867287326532))).map Grid.toRows)
private def box30328_26_gram244_run32 : Option (Grid 12) := box30328_26_gram244_run32Rows.map Grid.ofRows
private theorem box30328_26_gram244_run32_eq : (box30328_26_gram244_run0.bind (run row30328Orientation.signs 25 0x8320827632767685638572856583807386538253538263728052873276328532653263b88276876565835382867287326532)) = box30328_26_gram244_run32 := by decide +kernel

private theorem box30328_26_gram244_run : box30328_26_gram242_right.bind (run row30328Orientation.signs 57 0x8320827632767685638572856583807386538253538263728052873276328532653263b8827687656583538286728732653263b882b6865386a0b2a063b886738052873272a063b8825365b086a082a3a853a672a3726372a072607272a0a8b7827380738753a253a37253103210b3703170) = box30328_26_gram244_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x8320827632767685638572856583807386538253538263728052873276328532653263b8827687656583538286728732653263b882b6865386a0b2a063b886738052873272a063b8825365b086a082a3a853a672a3726372a072607272a0a8b7827380738753a253a37253103210b3703170 box30328_26_gram244_run0_eq (box30328_26_gram244_run32_eq)

def box30328_26_gram244 : Tree 12 := .close 57 0x8320827632767685638572856583807386538253538263728052873276328532653263b8827687656583538286728732653263b882b6865386a0b2a063b886738052873272a063b8825365b086a082a3a853a672a3726372a072607272a0a8b7827380738753a253a37253103210b3703170
private theorem box30328_26_gram244_checked : box30328_26_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram242_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram244_run (by decide +kernel)

def box30328_26_gram242 : Tree 12 := .split 30 0x317271b065a0b3a072a032a0a372a0726072b071a051327071203120721072b571a5a172b052b27171b0721072b571a5b0a5a172b052b27172a02150 0 7 (84273847033508) box30328_26_gram243 box30328_26_gram244
private theorem box30328_26_gram242_checked : box30328_26_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram240_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram242_run box30328_26_gram242_left_eq box30328_26_gram242_right_eq box30328_26_gram243_checked box30328_26_gram244_checked

def box30328_26_gram240 : Tree 12 := .split 8 0x71a5a072a051712072b5a1b5b2a5ba75 0 5 (129547090978453) box30328_26_gram241 box30328_26_gram242
theorem box30328_26_gram240_checked : box30328_26_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram214_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram240_run box30328_26_gram240_left_eq box30328_26_gram240_right_eq box30328_26_gram241_checked box30328_26_gram242_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
