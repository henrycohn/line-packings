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
private def box30328_26_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram215_left.bind (run row30328Orientation.signs 32 0xa05172b571a5a172b052b27171b072a072b5a0b571a5b0a5a172b052b271a05171b072a072b5a0b571a5b0a5a172b052b27171b072a0b052b271a05172a072b571a5b0a5a172b271a05171b072a072b5a0b571a5a172b052b27171b072a031204210a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_26_gram216_run0 : Option (Grid 12) := box30328_26_gram216_run0Rows.map Grid.ofRows
private theorem box30328_26_gram216_run0_eq : (box30328_26_gram215_left.bind (run row30328Orientation.signs 32 0xa05172b571a5a172b052b27171b072a072b5a0b571a5b0a5a172b052b271a05171b072a072b5a0b571a5b0a5a172b052b27171b072a0b052b271a05172a072b571a5b0a5a172b271a05171b072a072b5a0b571a5a172b052b27171b072a031204210a0b5b0a5b052a0512150)) = box30328_26_gram216_run0 := by decide +kernel

private def box30328_26_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram216_run0.bind (run row30328Orientation.signs 22 0xa05172b571a5a172b052b27171b072a072b5a0b571a5b0a5a172b052b271a05171b072a072b5a0b571a5b0a5))).map Grid.toRows)
private def box30328_26_gram216_run32 : Option (Grid 12) := box30328_26_gram216_run32Rows.map Grid.ofRows
private theorem box30328_26_gram216_run32_eq : (box30328_26_gram216_run0.bind (run row30328Orientation.signs 22 0xa05172b571a5a172b052b27171b072a072b5a0b571a5b0a5a172b052b271a05171b072a072b5a0b571a5b0a5)) = box30328_26_gram216_run32 := by decide +kernel

private theorem box30328_26_gram216_run : box30328_26_gram215_left.bind (run row30328Orientation.signs 54 0xa05172b571a5a172b052b27171b072a072b5a0b571a5b0a5a172b052b271a05171b072a072b5a0b571a5b0a5a172b052b27171b072a0b052b271a05172a072b571a5b0a5a172b271a05171b072a072b5a0b571a5a172b052b27171b072a031204210a0b5b0a5b052a0512150) = box30328_26_gram216_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0xa05172b571a5a172b052b27171b072a072b5a0b571a5b0a5a172b052b271a05171b072a072b5a0b571a5b0a5a172b052b27171b072a0b052b271a05172a072b571a5b0a5a172b271a05171b072a072b5a0b571a5a172b052b27171b072a031204210a0b5b0a5b052a0512150 box30328_26_gram216_run0_eq (box30328_26_gram216_run32_eq)

private def box30328_26_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram216_run32 0 0 0 7 (84273847033508) false).map Grid.toRows)
private def box30328_26_gram216_left : Option (Grid 12) := box30328_26_gram216_leftRows.map Grid.ofRows
private theorem box30328_26_gram216_left_eq : splitChild? row30328Orientation.signs box30328_26_gram216_run32 0 0 0 7 (84273847033508) false = box30328_26_gram216_left := by decide +kernel

private def box30328_26_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram216_run32 0 0 0 7 (84273847033508) true).map Grid.toRows)
private def box30328_26_gram216_right : Option (Grid 12) := box30328_26_gram216_rightRows.map Grid.ofRows
private theorem box30328_26_gram216_right_eq : splitChild? row30328Orientation.signs box30328_26_gram216_run32 0 0 0 7 (84273847033508) true = box30328_26_gram216_right := by decide +kernel

private def box30328_26_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram216_left.bind (run row30328Orientation.signs 17 0xa150321043b8b370317031b771b0b3a0ba70a372a0726072b271b071327071207210))).map Grid.toRows)
private def box30328_26_gram217_run0 : Option (Grid 12) := box30328_26_gram217_run0Rows.map Grid.ofRows
private theorem box30328_26_gram217_run0_eq : (box30328_26_gram216_left.bind (run row30328Orientation.signs 17 0xa150321043b8b370317031b771b0b3a0ba70a372a0726072b271b071327071207210)) = box30328_26_gram217_run0 := by decide +kernel

private theorem box30328_26_gram217_run : box30328_26_gram216_left.bind (run row30328Orientation.signs 17 0xa150321043b8b370317031b771b0b3a0ba70a372a0726072b271b071327071207210) = box30328_26_gram217_run0 :=
  box30328_26_gram217_run0_eq

private def box30328_26_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram217_run0 0 0 5 7 (-198587027290023) false).map Grid.toRows)
private def box30328_26_gram217_left : Option (Grid 12) := box30328_26_gram217_leftRows.map Grid.ofRows
private theorem box30328_26_gram217_left_eq : splitChild? row30328Orientation.signs box30328_26_gram217_run0 0 0 5 7 (-198587027290023) false = box30328_26_gram217_left := by decide +kernel

private def box30328_26_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram217_run0 0 0 5 7 (-198587027290023) true).map Grid.toRows)
private def box30328_26_gram217_right : Option (Grid 12) := box30328_26_gram217_rightRows.map Grid.ofRows
private theorem box30328_26_gram217_right_eq : splitChild? row30328Orientation.signs box30328_26_gram217_run0 0 0 5 7 (-198587027290023) true = box30328_26_gram217_right := by decide +kernel

private def box30328_26_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram217_left.bind (run row30328Orientation.signs 32 0x827674838073a253825353828672a372a072607280528732a43287b072a082768073a253825353828672a372a0728052873287b072a082768073a253825353828672a372a0728052873287b072a08276a253825353828672a0728052873287b072a043b882768073a2538253538286728052873287b08276867280528732827682538672873253b782b68672a3728732b370b41082b6865382536532b07163b882b68653637265b072a0b250321086baa853a372a0726072403131707120721053b772b571a5ba75))).map Grid.toRows)
private def box30328_26_gram218_run0 : Option (Grid 12) := box30328_26_gram218_run0Rows.map Grid.ofRows
private theorem box30328_26_gram218_run0_eq : (box30328_26_gram217_left.bind (run row30328Orientation.signs 32 0x827674838073a253825353828672a372a072607280528732a43287b072a082768073a253825353828672a372a0728052873287b072a082768073a253825353828672a372a0728052873287b072a08276a253825353828672a0728052873287b072a043b882768073a2538253538286728052873287b08276867280528732827682538672873253b782b68672a3728732b370b41082b6865382536532b07163b882b68653637265b072a0b250321086baa853a372a0726072403131707120721053b772b571a5ba75)) = box30328_26_gram218_run0 := by decide +kernel

private def box30328_26_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram218_run0.bind (run row30328Orientation.signs 32 0x827674838073a253825353828672a372a072607280528732a43287b072a082768073a253825353828672a372a0728052873287b072a082768073a253825353828672a372a0728052873287b072a08276a253825353828672a0728052873287b072a043b882768073a2538253538286728052873287b08276867280528732827682538672873253b7))).map Grid.toRows)
private def box30328_26_gram218_run32 : Option (Grid 12) := box30328_26_gram218_run32Rows.map Grid.ofRows
private theorem box30328_26_gram218_run32_eq : (box30328_26_gram218_run0.bind (run row30328Orientation.signs 32 0x827674838073a253825353828672a372a072607280528732a43287b072a082768073a253825353828672a372a0728052873287b072a082768073a253825353828672a372a0728052873287b072a08276a253825353828672a0728052873287b072a043b882768073a2538253538286728052873287b08276867280528732827682538672873253b7)) = box30328_26_gram218_run32 := by decide +kernel

private def box30328_26_gram218_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram218_run32.bind (run row30328Orientation.signs 32 0x827674838073a253825353828672a372a072607280528732a43287b072a082768073a253825353828672a372a0728052873287b072a082768073a253825353828672a372a0728052))).map Grid.toRows)
private def box30328_26_gram218_run64 : Option (Grid 12) := box30328_26_gram218_run64Rows.map Grid.ofRows
private theorem box30328_26_gram218_run64_eq : (box30328_26_gram218_run32.bind (run row30328Orientation.signs 32 0x827674838073a253825353828672a372a072607280528732a43287b072a082768073a253825353828672a372a0728052873287b072a082768073a253825353828672a372a0728052)) = box30328_26_gram218_run64 := by decide +kernel

private def box30328_26_gram218_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram218_run64.bind (run row30328Orientation.signs 4 0x827674838073a253))).map Grid.toRows)
private def box30328_26_gram218_run96 : Option (Grid 12) := box30328_26_gram218_run96Rows.map Grid.ofRows
private theorem box30328_26_gram218_run96_eq : (box30328_26_gram218_run64.bind (run row30328Orientation.signs 4 0x827674838073a253)) = box30328_26_gram218_run96 := by decide +kernel

private theorem box30328_26_gram218_run : box30328_26_gram217_left.bind (run row30328Orientation.signs 100 0x827674838073a253825353828672a372a072607280528732a43287b072a082768073a253825353828672a372a0728052873287b072a082768073a253825353828672a372a0728052873287b072a08276a253825353828672a0728052873287b072a043b882768073a2538253538286728052873287b08276867280528732827682538672873253b782b68672a3728732b370b41082b6865382536532b07163b882b68653637265b072a0b250321086baa853a372a0726072403131707120721053b772b571a5ba75) = box30328_26_gram218_run96 :=
  run_from_eq row30328Orientation.signs 32 68 0x827674838073a253825353828672a372a072607280528732a43287b072a082768073a253825353828672a372a0728052873287b072a082768073a253825353828672a372a0728052873287b072a08276a253825353828672a0728052873287b072a043b882768073a2538253538286728052873287b08276867280528732827682538672873253b782b68672a3728732b370b41082b6865382536532b07163b882b68653637265b072a0b250321086baa853a372a0726072403131707120721053b772b571a5ba75 box30328_26_gram218_run0_eq (run_from_eq row30328Orientation.signs 32 36 0x827674838073a253825353828672a372a072607280528732a43287b072a082768073a253825353828672a372a0728052873287b072a082768073a253825353828672a372a0728052873287b072a08276a253825353828672a0728052873287b072a043b882768073a2538253538286728052873287b08276867280528732827682538672873253b7 box30328_26_gram218_run32_eq (run_from_eq row30328Orientation.signs 32 4 0x827674838073a253825353828672a372a072607280528732a43287b072a082768073a253825353828672a372a0728052873287b072a082768073a253825353828672a372a0728052 box30328_26_gram218_run64_eq (box30328_26_gram218_run96_eq)))

private def box30328_26_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram218_run96 0 0 0 5 (123887935485335) false).map Grid.toRows)
private def box30328_26_gram218_left : Option (Grid 12) := box30328_26_gram218_leftRows.map Grid.ofRows
private theorem box30328_26_gram218_left_eq : splitChild? row30328Orientation.signs box30328_26_gram218_run96 0 0 0 5 (123887935485335) false = box30328_26_gram218_left := by decide +kernel

private def box30328_26_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram218_run96 0 0 0 5 (123887935485335) true).map Grid.toRows)
private def box30328_26_gram218_right : Option (Grid 12) := box30328_26_gram218_rightRows.map Grid.ofRows
private theorem box30328_26_gram218_right_eq : splitChild? row30328Orientation.signs box30328_26_gram218_run96 0 0 0 5 (123887935485335) true = box30328_26_gram218_right := by decide +kernel

private def box30328_26_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram218_left.bind (run row30328Orientation.signs 32 0xa263a643a24343a2a3726372a342a432643242717461436164317480a250712031207210321064a963b87483a48243828672a37263726172a072a8328732a43274b14271a0514231403187b0a6b071b072a0a850b15031502150))).map Grid.toRows)
private def box30328_26_gram219_run0 : Option (Grid 12) := box30328_26_gram219_run0Rows.map Grid.ofRows
private theorem box30328_26_gram219_run0_eq : (box30328_26_gram218_left.bind (run row30328Orientation.signs 32 0xa263a643a24343a2a3726372a342a432643242717461436164317480a250712031207210321064a963b87483a48243828672a37263726172a072a8328732a43274b14271a0514231403187b0a6b071b072a0a850b15031502150)) = box30328_26_gram219_run0 := by decide +kernel

private def box30328_26_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram219_run0.bind (run row30328Orientation.signs 13 0xa263a643a24343a2a3726372a342a43264324271746143616431))).map Grid.toRows)
private def box30328_26_gram219_run32 : Option (Grid 12) := box30328_26_gram219_run32Rows.map Grid.ofRows
private theorem box30328_26_gram219_run32_eq : (box30328_26_gram219_run0.bind (run row30328Orientation.signs 13 0xa263a643a24343a2a3726372a342a43264324271746143616431)) = box30328_26_gram219_run32 := by decide +kernel

private theorem box30328_26_gram219_run : box30328_26_gram218_left.bind (run row30328Orientation.signs 45 0xa263a643a24343a2a3726372a342a432643242717461436164317480a250712031207210321064a963b87483a48243828672a37263726172a072a8328732a43274b14271a0514231403187b0a6b071b072a0a850b15031502150) = box30328_26_gram219_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0xa263a643a24343a2a3726372a342a432643242717461436164317480a250712031207210321064a963b87483a48243828672a37263726172a072a8328732a43274b14271a0514231403187b0a6b071b072a0a850b15031502150 box30328_26_gram219_run0_eq (box30328_26_gram219_run32_eq)

def box30328_26_gram219 : Tree 12 := .close 45 0xa263a643a24343a2a3726372a342a432643242717461436164317480a250712031207210321064a963b87483a48243828672a37263726172a072a8328732a43274b14271a0514231403187b0a6b071b072a0a850b15031502150
private theorem box30328_26_gram219_checked : box30328_26_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram218_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram219_run (by decide +kernel)

private def box30328_26_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram218_right.bind (run row30328Orientation.signs 28 0xa64343a2a672a372a342a43264324271746143617120321064a963b8a253a482748243826172a83274b142714231a6b0a850315021505310))).map Grid.toRows)
private def box30328_26_gram220_run0 : Option (Grid 12) := box30328_26_gram220_run0Rows.map Grid.ofRows
private theorem box30328_26_gram220_run0_eq : (box30328_26_gram218_right.bind (run row30328Orientation.signs 28 0xa64343a2a672a372a342a43264324271746143617120321064a963b8a253a482748243826172a83274b142714231a6b0a850315021505310)) = box30328_26_gram220_run0 := by decide +kernel

private theorem box30328_26_gram220_run : box30328_26_gram218_right.bind (run row30328Orientation.signs 28 0xa64343a2a672a372a342a43264324271746143617120321064a963b8a253a482748243826172a83274b142714231a6b0a850315021505310) = box30328_26_gram220_run0 :=
  box30328_26_gram220_run0_eq

def box30328_26_gram220 : Tree 12 := .close 28 0xa64343a2a672a372a342a43264324271746143617120321064a963b8a253a482748243826172a83274b142714231a6b0a850315021505310
private theorem box30328_26_gram220_checked : box30328_26_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram218_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram220_run (by decide +kernel)

def box30328_26_gram218 : Tree 12 := .split 100 0x827674838073a253825353828672a372a072607280528732a43287b072a082768073a253825353828672a372a0728052873287b072a082768073a253825353828672a372a0728052873287b072a08276a253825353828672a0728052873287b072a043b882768073a2538253538286728052873287b08276867280528732827682538672873253b782b68672a3728732b370b41082b6865382536532b07163b882b68653637265b072a0b250321086baa853a372a0726072403131707120721053b772b571a5ba75 0 5 (123887935485335) box30328_26_gram219 box30328_26_gram220
private theorem box30328_26_gram218_checked : box30328_26_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram217_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram218_run box30328_26_gram218_left_eq box30328_26_gram218_right_eq box30328_26_gram219_checked box30328_26_gram220_checked

private def box30328_26_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram217_right.bind (run row30328Orientation.signs 32 0xa432427174614361643176b0746064a96385658374838653a253a3726372617260528732a4324271a6b076b065b07410321063b843b882b686536572a37263726072b0714231403165b0a27031707120b410721053b772b571a5ba75))).map Grid.toRows)
private def box30328_26_gram221_run0 : Option (Grid 12) := box30328_26_gram221_run0Rows.map Grid.ofRows
private theorem box30328_26_gram221_run0_eq : (box30328_26_gram217_right.bind (run row30328Orientation.signs 32 0xa432427174614361643176b0746064a96385658374838653a253a3726372617260528732a4324271a6b076b065b07410321063b843b882b686536572a37263726072b0714231403165b0a27031707120b410721053b772b571a5ba75)) = box30328_26_gram221_run0 := by decide +kernel

private def box30328_26_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram221_run0.bind (run row30328Orientation.signs 14 0xa432427174614361643176b0746064a96385658374838653a253a372))).map Grid.toRows)
private def box30328_26_gram221_run32 : Option (Grid 12) := box30328_26_gram221_run32Rows.map Grid.ofRows
private theorem box30328_26_gram221_run32_eq : (box30328_26_gram221_run0.bind (run row30328Orientation.signs 14 0xa432427174614361643176b0746064a96385658374838653a253a372)) = box30328_26_gram221_run32 := by decide +kernel

private theorem box30328_26_gram221_run : box30328_26_gram217_right.bind (run row30328Orientation.signs 46 0xa432427174614361643176b0746064a96385658374838653a253a3726372617260528732a4324271a6b076b065b07410321063b843b882b686536572a37263726072b0714231403165b0a27031707120b410721053b772b571a5ba75) = box30328_26_gram221_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0xa432427174614361643176b0746064a96385658374838653a253a3726372617260528732a4324271a6b076b065b07410321063b843b882b686536572a37263726072b0714231403165b0a27031707120b410721053b772b571a5ba75 box30328_26_gram221_run0_eq (box30328_26_gram221_run32_eq)

def box30328_26_gram221 : Tree 12 := .close 46 0xa432427174614361643176b0746064a96385658374838653a253a3726372617260528732a4324271a6b076b065b07410321063b843b882b686536572a37263726072b0714231403165b0a27031707120b410721053b772b571a5ba75
private theorem box30328_26_gram221_checked : box30328_26_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram217_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram221_run (by decide +kernel)

def box30328_26_gram217 : Tree 12 := .split 17 0xa150321043b8b370317031b771b0b3a0ba70a372a0726072b271b071327071207210 5 7 (-198587027290023) box30328_26_gram218 box30328_26_gram221
private theorem box30328_26_gram217_checked : box30328_26_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram216_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram217_run box30328_26_gram217_left_eq box30328_26_gram217_right_eq box30328_26_gram218_checked box30328_26_gram221_checked

private def box30328_26_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram216_right.bind (run row30328Orientation.signs 2 0xa172b271))).map Grid.toRows)
private def box30328_26_gram222_run0 : Option (Grid 12) := box30328_26_gram222_run0Rows.map Grid.ofRows
private theorem box30328_26_gram222_run0_eq : (box30328_26_gram216_right.bind (run row30328Orientation.signs 2 0xa172b271)) = box30328_26_gram222_run0 := by decide +kernel

private theorem box30328_26_gram222_run : box30328_26_gram216_right.bind (run row30328Orientation.signs 2 0xa172b271) = box30328_26_gram222_run0 :=
  box30328_26_gram222_run0_eq

private def box30328_26_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram222_run0 0 0 5 7 (-198587027290023) false).map Grid.toRows)
private def box30328_26_gram222_left : Option (Grid 12) := box30328_26_gram222_leftRows.map Grid.ofRows
private theorem box30328_26_gram222_left_eq : splitChild? row30328Orientation.signs box30328_26_gram222_run0 0 0 5 7 (-198587027290023) false = box30328_26_gram222_left := by decide +kernel

private def box30328_26_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram222_run0 0 0 5 7 (-198587027290023) true).map Grid.toRows)
private def box30328_26_gram222_right : Option (Grid 12) := box30328_26_gram222_rightRows.map Grid.ofRows
private theorem box30328_26_gram222_right_eq : splitChild? row30328Orientation.signs box30328_26_gram222_run0 0 0 5 7 (-198587027290023) true = box30328_26_gram222_right := by decide +kernel

private def box30328_26_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram222_left.bind (run row30328Orientation.signs 5 0x74b1b3a0a370a0b5ba75))).map Grid.toRows)
private def box30328_26_gram223_run0 : Option (Grid 12) := box30328_26_gram223_run0Rows.map Grid.ofRows
private theorem box30328_26_gram223_run0_eq : (box30328_26_gram222_left.bind (run row30328Orientation.signs 5 0x74b1b3a0a370a0b5ba75)) = box30328_26_gram223_run0 := by decide +kernel

private theorem box30328_26_gram223_run : box30328_26_gram222_left.bind (run row30328Orientation.signs 5 0x74b1b3a0a370a0b5ba75) = box30328_26_gram223_run0 :=
  box30328_26_gram223_run0_eq

private def box30328_26_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram223_run0 0 0 0 5 (123887935485335) false).map Grid.toRows)
private def box30328_26_gram223_left : Option (Grid 12) := box30328_26_gram223_leftRows.map Grid.ofRows
private theorem box30328_26_gram223_left_eq : splitChild? row30328Orientation.signs box30328_26_gram223_run0 0 0 0 5 (123887935485335) false = box30328_26_gram223_left := by decide +kernel

private def box30328_26_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram223_run0 0 0 0 5 (123887935485335) true).map Grid.toRows)
private def box30328_26_gram223_right : Option (Grid 12) := box30328_26_gram223_rightRows.map Grid.ofRows
private theorem box30328_26_gram223_right_eq : splitChild? row30328Orientation.signs box30328_26_gram223_run0 0 0 0 5 (123887935485335) true = box30328_26_gram223_right := by decide +kernel

private def box30328_26_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram223_left.bind (run row30328Orientation.signs 13 0x8073875343b853b731b7b370312072b571a5b0a5b052a0512150))).map Grid.toRows)
private def box30328_26_gram224_run0 : Option (Grid 12) := box30328_26_gram224_run0Rows.map Grid.ofRows
private theorem box30328_26_gram224_run0_eq : (box30328_26_gram223_left.bind (run row30328Orientation.signs 13 0x8073875343b853b731b7b370312072b571a5b0a5b052a0512150)) = box30328_26_gram224_run0 := by decide +kernel

private theorem box30328_26_gram224_run : box30328_26_gram223_left.bind (run row30328Orientation.signs 13 0x8073875343b853b731b7b370312072b571a5b0a5b052a0512150) = box30328_26_gram224_run0 :=
  box30328_26_gram224_run0_eq

private def box30328_26_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram224_run0 0 0 0 7 (89933002526626) false).map Grid.toRows)
private def box30328_26_gram224_left : Option (Grid 12) := box30328_26_gram224_leftRows.map Grid.ofRows
private theorem box30328_26_gram224_left_eq : splitChild? row30328Orientation.signs box30328_26_gram224_run0 0 0 0 7 (89933002526626) false = box30328_26_gram224_left := by decide +kernel

private def box30328_26_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram224_run0 0 0 0 7 (89933002526626) true).map Grid.toRows)
private def box30328_26_gram224_right : Option (Grid 12) := box30328_26_gram224_rightRows.map Grid.ofRows
private theorem box30328_26_gram224_right_eq : splitChild? row30328Orientation.signs box30328_26_gram224_run0 0 0 0 7 (89933002526626) true = box30328_26_gram224_right := by decide +kernel

private def box30328_26_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram224_left.bind (run row30328Orientation.signs 32 0xa64343a2a43264324271746143616431748064a963b874838073a48243828672a8328732a63263b882b6a2538672a3728732a43282b68653a253825386ba43b853b74271a6b065b0b37063708230b410741053103210a853a672a372637261726072b071423140313270317071207210))).map Grid.toRows)
private def box30328_26_gram225_run0 : Option (Grid 12) := box30328_26_gram225_run0Rows.map Grid.ofRows
private theorem box30328_26_gram225_run0_eq : (box30328_26_gram224_left.bind (run row30328Orientation.signs 32 0xa64343a2a43264324271746143616431748064a963b874838073a48243828672a8328732a63263b882b6a2538672a3728732a43282b68653a253825386ba43b853b74271a6b065b0b37063708230b410741053103210a853a672a372637261726072b071423140313270317071207210)) = box30328_26_gram225_run0 := by decide +kernel

private def box30328_26_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram225_run0.bind (run row30328Orientation.signs 24 0xa64343a2a43264324271746143616431748064a963b874838073a48243828672a8328732a63263b882b6a2538672a372))).map Grid.toRows)
private def box30328_26_gram225_run32 : Option (Grid 12) := box30328_26_gram225_run32Rows.map Grid.ofRows
private theorem box30328_26_gram225_run32_eq : (box30328_26_gram225_run0.bind (run row30328Orientation.signs 24 0xa64343a2a43264324271746143616431748064a963b874838073a48243828672a8328732a63263b882b6a2538672a372)) = box30328_26_gram225_run32 := by decide +kernel

private theorem box30328_26_gram225_run : box30328_26_gram224_left.bind (run row30328Orientation.signs 56 0xa64343a2a43264324271746143616431748064a963b874838073a48243828672a8328732a63263b882b6a2538672a3728732a43282b68653a253825386ba43b853b74271a6b065b0b37063708230b410741053103210a853a672a372637261726072b071423140313270317071207210) = box30328_26_gram225_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0xa64343a2a43264324271746143616431748064a963b874838073a48243828672a8328732a63263b882b6a2538672a3728732a43282b68653a253825386ba43b853b74271a6b065b0b37063708230b410741053103210a853a672a372637261726072b071423140313270317071207210 box30328_26_gram225_run0_eq (box30328_26_gram225_run32_eq)

def box30328_26_gram225 : Tree 12 := .close 56 0xa64343a2a43264324271746143616431748064a963b874838073a48243828672a8328732a63263b882b6a2538672a3728732a43282b68653a253825386ba43b853b74271a6b065b0b37063708230b410741053103210a853a672a372637261726072b071423140313270317071207210
private theorem box30328_26_gram225_checked : box30328_26_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram224_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram225_run (by decide +kernel)

private def box30328_26_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram224_right.bind (run row30328Orientation.signs 32 0x42a34263a2535382a372637276328532643242714361748064a963b88276748372638653a2538253a482538243828052a8328732a6326532a432427163b8827674838653a2538732653263b843b882b68653b41063b8a37265324231403186ba43b8a853a2538253a3726372a6b065b08230b4105310321053b7617260724031b3703170725071507230))).map Grid.toRows)
private def box30328_26_gram226_run0 : Option (Grid 12) := box30328_26_gram226_run0Rows.map Grid.ofRows
private theorem box30328_26_gram226_run0_eq : (box30328_26_gram224_right.bind (run row30328Orientation.signs 32 0x42a34263a2535382a372637276328532643242714361748064a963b88276748372638653a2538253a482538243828052a8328732a6326532a432427163b8827674838653a2538732653263b843b882b68653b41063b8a37265324231403186ba43b8a853a2538253a3726372a6b065b08230b4105310321053b7617260724031b3703170725071507230)) = box30328_26_gram226_run0 := by decide +kernel

private def box30328_26_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram226_run0.bind (run row30328Orientation.signs 32 0x42a34263a2535382a372637276328532643242714361748064a963b88276748372638653a2538253a482538243828052a8328732a6326532a432427163b8827674838653a25387326532))).map Grid.toRows)
private def box30328_26_gram226_run32 : Option (Grid 12) := box30328_26_gram226_run32Rows.map Grid.ofRows
private theorem box30328_26_gram226_run32_eq : (box30328_26_gram226_run0.bind (run row30328Orientation.signs 32 0x42a34263a2535382a372637276328532643242714361748064a963b88276748372638653a2538253a482538243828052a8328732a6326532a432427163b8827674838653a25387326532)) = box30328_26_gram226_run32 := by decide +kernel

private def box30328_26_gram226_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram226_run32.bind (run row30328Orientation.signs 5 0x42a34263a2535382a372))).map Grid.toRows)
private def box30328_26_gram226_run64 : Option (Grid 12) := box30328_26_gram226_run64Rows.map Grid.ofRows
private theorem box30328_26_gram226_run64_eq : (box30328_26_gram226_run32.bind (run row30328Orientation.signs 5 0x42a34263a2535382a372)) = box30328_26_gram226_run64 := by decide +kernel

private theorem box30328_26_gram226_run : box30328_26_gram224_right.bind (run row30328Orientation.signs 69 0x42a34263a2535382a372637276328532643242714361748064a963b88276748372638653a2538253a482538243828052a8328732a6326532a432427163b8827674838653a2538732653263b843b882b68653b41063b8a37265324231403186ba43b8a853a2538253a3726372a6b065b08230b4105310321053b7617260724031b3703170725071507230) = box30328_26_gram226_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x42a34263a2535382a372637276328532643242714361748064a963b88276748372638653a2538253a482538243828052a8328732a6326532a432427163b8827674838653a2538732653263b843b882b68653b41063b8a37265324231403186ba43b8a853a2538253a3726372a6b065b08230b4105310321053b7617260724031b3703170725071507230 box30328_26_gram226_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x42a34263a2535382a372637276328532643242714361748064a963b88276748372638653a2538253a482538243828052a8328732a6326532a432427163b8827674838653a25387326532 box30328_26_gram226_run32_eq (box30328_26_gram226_run64_eq))

def box30328_26_gram226 : Tree 12 := .close 69 0x42a34263a2535382a372637276328532643242714361748064a963b88276748372638653a2538253a482538243828052a8328732a6326532a432427163b8827674838653a2538732653263b843b882b68653b41063b8a37265324231403186ba43b8a853a2538253a3726372a6b065b08230b4105310321053b7617260724031b3703170725071507230
private theorem box30328_26_gram226_checked : box30328_26_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram224_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram226_run (by decide +kernel)

def box30328_26_gram224 : Tree 12 := .split 13 0x8073875343b853b731b7b370312072b571a5b0a5b052a0512150 0 7 (89933002526626) box30328_26_gram225 box30328_26_gram226
private theorem box30328_26_gram224_checked : box30328_26_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram223_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram224_run box30328_26_gram224_left_eq box30328_26_gram224_right_eq box30328_26_gram225_checked box30328_26_gram226_checked

private def box30328_26_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram223_right.bind (run row30328Orientation.signs 32 0x64a963b8827680736073a4824382867280526052a832427187b0a6b0a850873063b86587827680526052873043b86587827674838073805287b08730b41082768073867280528732a4324271403187b043b882b6867280528732b41082b674838672873282b6865363b886baa8538253a3726372a6b065b0823053103210807387536172607242313170315043b853b731b772b571a532a0b370b250a150a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_26_gram227_run0 : Option (Grid 12) := box30328_26_gram227_run0Rows.map Grid.ofRows
private theorem box30328_26_gram227_run0_eq : (box30328_26_gram223_right.bind (run row30328Orientation.signs 32 0x64a963b8827680736073a4824382867280526052a832427187b0a6b0a850873063b86587827680526052873043b86587827674838073805287b08730b41082768073867280528732a4324271403187b043b882b6867280528732b41082b674838672873282b6865363b886baa8538253a3726372a6b065b0823053103210807387536172607242313170315043b853b731b772b571a532a0b370b250a150a0b5b0a5b052a0512150)) = box30328_26_gram227_run0 := by decide +kernel

private def box30328_26_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram227_run0.bind (run row30328Orientation.signs 32 0x64a963b8827680736073a4824382867280526052a832427187b0a6b0a850873063b86587827680526052873043b86587827674838073805287b08730b41082768073867280528732a4324271403187b043b882b6867280528732b41082b674838672873282b68653))).map Grid.toRows)
private def box30328_26_gram227_run32 : Option (Grid 12) := box30328_26_gram227_run32Rows.map Grid.ofRows
private theorem box30328_26_gram227_run32_eq : (box30328_26_gram227_run0.bind (run row30328Orientation.signs 32 0x64a963b8827680736073a4824382867280526052a832427187b0a6b0a850873063b86587827680526052873043b86587827674838073805287b08730b41082768073867280528732a4324271403187b043b882b6867280528732b41082b674838672873282b68653)) = box30328_26_gram227_run32 := by decide +kernel

private def box30328_26_gram227_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram227_run32.bind (run row30328Orientation.signs 20 0x64a963b8827680736073a4824382867280526052a832427187b0a6b0a850873063b8658782768052))).map Grid.toRows)
private def box30328_26_gram227_run64 : Option (Grid 12) := box30328_26_gram227_run64Rows.map Grid.ofRows
private theorem box30328_26_gram227_run64_eq : (box30328_26_gram227_run32.bind (run row30328Orientation.signs 20 0x64a963b8827680736073a4824382867280526052a832427187b0a6b0a850873063b8658782768052)) = box30328_26_gram227_run64 := by decide +kernel

private theorem box30328_26_gram227_run : box30328_26_gram223_right.bind (run row30328Orientation.signs 84 0x64a963b8827680736073a4824382867280526052a832427187b0a6b0a850873063b86587827680526052873043b86587827674838073805287b08730b41082768073867280528732a4324271403187b043b882b6867280528732b41082b674838672873282b6865363b886baa8538253a3726372a6b065b0823053103210807387536172607242313170315043b853b731b772b571a532a0b370b250a150a0b5b0a5b052a0512150) = box30328_26_gram227_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x64a963b8827680736073a4824382867280526052a832427187b0a6b0a850873063b86587827680526052873043b86587827674838073805287b08730b41082768073867280528732a4324271403187b043b882b6867280528732b41082b674838672873282b6865363b886baa8538253a3726372a6b065b0823053103210807387536172607242313170315043b853b731b772b571a532a0b370b250a150a0b5b0a5b052a0512150 box30328_26_gram227_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x64a963b8827680736073a4824382867280526052a832427187b0a6b0a850873063b86587827680526052873043b86587827674838073805287b08730b41082768073867280528732a4324271403187b043b882b6867280528732b41082b674838672873282b68653 box30328_26_gram227_run32_eq (box30328_26_gram227_run64_eq))

private def box30328_26_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram227_run64 0 0 0 7 (89933002526626) false).map Grid.toRows)
private def box30328_26_gram227_left : Option (Grid 12) := box30328_26_gram227_leftRows.map Grid.ofRows
private theorem box30328_26_gram227_left_eq : splitChild? row30328Orientation.signs box30328_26_gram227_run64 0 0 0 7 (89933002526626) false = box30328_26_gram227_left := by decide +kernel

private def box30328_26_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram227_run64 0 0 0 7 (89933002526626) true).map Grid.toRows)
private def box30328_26_gram227_right : Option (Grid 12) := box30328_26_gram227_rightRows.map Grid.ofRows
private theorem box30328_26_gram227_right_eq : splitChild? row30328Orientation.signs box30328_26_gram227_run64 0 0 0 7 (89933002526626) true = box30328_26_gram227_right := by decide +kernel

private def box30328_26_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram227_left.bind (run row30328Orientation.signs 15 0x42a34263a2534361643131505310321064a953b7a432a6b0b37063703170))).map Grid.toRows)
private def box30328_26_gram228_run0 : Option (Grid 12) := box30328_26_gram228_run0Rows.map Grid.ofRows
private theorem box30328_26_gram228_run0_eq : (box30328_26_gram227_left.bind (run row30328Orientation.signs 15 0x42a34263a2534361643131505310321064a953b7a432a6b0b37063703170)) = box30328_26_gram228_run0 := by decide +kernel

private theorem box30328_26_gram228_run : box30328_26_gram227_left.bind (run row30328Orientation.signs 15 0x42a34263a2534361643131505310321064a953b7a432a6b0b37063703170) = box30328_26_gram228_run0 :=
  box30328_26_gram228_run0_eq

def box30328_26_gram228 : Tree 12 := .close 15 0x42a34263a2534361643131505310321064a953b7a432a6b0b37063703170
private theorem box30328_26_gram228_checked : box30328_26_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram227_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram228_run (by decide +kernel)

private def box30328_26_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram227_right.bind (run row30328Orientation.signs 21 0xa432436164a94263a2534382a3726172a432643264714271a6b074806370537087507250715087307230))).map Grid.toRows)
private def box30328_26_gram229_run0 : Option (Grid 12) := box30328_26_gram229_run0Rows.map Grid.ofRows
private theorem box30328_26_gram229_run0_eq : (box30328_26_gram227_right.bind (run row30328Orientation.signs 21 0xa432436164a94263a2534382a3726172a432643264714271a6b074806370537087507250715087307230)) = box30328_26_gram229_run0 := by decide +kernel

private theorem box30328_26_gram229_run : box30328_26_gram227_right.bind (run row30328Orientation.signs 21 0xa432436164a94263a2534382a3726172a432643264714271a6b074806370537087507250715087307230) = box30328_26_gram229_run0 :=
  box30328_26_gram229_run0_eq

def box30328_26_gram229 : Tree 12 := .close 21 0xa432436164a94263a2534382a3726172a432643264714271a6b074806370537087507250715087307230
private theorem box30328_26_gram229_checked : box30328_26_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram227_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram229_run (by decide +kernel)

def box30328_26_gram227 : Tree 12 := .split 84 0x64a963b8827680736073a4824382867280526052a832427187b0a6b0a850873063b86587827680526052873043b86587827674838073805287b08730b41082768073867280528732a4324271403187b043b882b6867280528732b41082b674838672873282b6865363b886baa8538253a3726372a6b065b0823053103210807387536172607242313170315043b853b731b772b571a532a0b370b250a150a0b5b0a5b052a0512150 0 7 (89933002526626) box30328_26_gram228 box30328_26_gram229
private theorem box30328_26_gram227_checked : box30328_26_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram223_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram227_run box30328_26_gram227_left_eq box30328_26_gram227_right_eq box30328_26_gram228_checked box30328_26_gram229_checked

def box30328_26_gram223 : Tree 12 := .split 5 0x74b1b3a0a370a0b5ba75 0 5 (123887935485335) box30328_26_gram224 box30328_26_gram227
private theorem box30328_26_gram223_checked : box30328_26_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram222_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram223_run box30328_26_gram223_left_eq box30328_26_gram223_right_eq box30328_26_gram224_checked box30328_26_gram227_checked

private def box30328_26_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram222_right.bind (run row30328Orientation.signs 32 0x614343a26382a372637261727632643242717461436174803150712064a9728682767685638572858653a2538253a4825382438261728052a8328732a6327632853265324271a48063b8658782767483a853a25353828672a07280528732a432403143b882b680738653a3728762b41086ba63b882b68673a8538753a2538253a3726372423140318230321043b853b78073875363a24271a6b065b0b3703170b410741053b731b7a072607274b1b071b3a0a3707120721072b5a0b571a5ba75))).map Grid.toRows)
private def box30328_26_gram230_run0 : Option (Grid 12) := box30328_26_gram230_run0Rows.map Grid.ofRows
private theorem box30328_26_gram230_run0_eq : (box30328_26_gram222_right.bind (run row30328Orientation.signs 32 0x614343a26382a372637261727632643242717461436174803150712064a9728682767685638572858653a2538253a4825382438261728052a8328732a6327632853265324271a48063b8658782767483a853a25353828672a07280528732a432403143b882b680738653a3728762b41086ba63b882b68673a8538753a2538253a3726372423140318230321043b853b78073875363a24271a6b065b0b3703170b410741053b731b7a072607274b1b071b3a0a3707120721072b5a0b571a5ba75)) = box30328_26_gram230_run0 := by decide +kernel

private def box30328_26_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram230_run0.bind (run row30328Orientation.signs 32 0x614343a26382a372637261727632643242717461436174803150712064a9728682767685638572858653a2538253a4825382438261728052a8328732a6327632853265324271a48063b8658782767483a853a25353828672a07280528732a432403143b882b680738653a3728762b41086ba63b882b68673a8538753a2538253))).map Grid.toRows)
private def box30328_26_gram230_run32 : Option (Grid 12) := box30328_26_gram230_run32Rows.map Grid.ofRows
private theorem box30328_26_gram230_run32_eq : (box30328_26_gram230_run0.bind (run row30328Orientation.signs 32 0x614343a26382a372637261727632643242717461436174803150712064a9728682767685638572858653a2538253a4825382438261728052a8328732a6327632853265324271a48063b8658782767483a853a25353828672a07280528732a432403143b882b680738653a3728762b41086ba63b882b68673a8538753a2538253)) = box30328_26_gram230_run32 := by decide +kernel

private def box30328_26_gram230_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram230_run32.bind (run row30328Orientation.signs 32 0x614343a26382a372637261727632643242717461436174803150712064a9728682767685638572858653a2538253a4825382438261728052a8328732a6327632))).map Grid.toRows)
private def box30328_26_gram230_run64 : Option (Grid 12) := box30328_26_gram230_run64Rows.map Grid.ofRows
private theorem box30328_26_gram230_run64_eq : (box30328_26_gram230_run32.bind (run row30328Orientation.signs 32 0x614343a26382a372637261727632643242717461436174803150712064a9728682767685638572858653a2538253a4825382438261728052a8328732a6327632)) = box30328_26_gram230_run64 := by decide +kernel

private theorem box30328_26_gram230_run : box30328_26_gram222_right.bind (run row30328Orientation.signs 96 0x614343a26382a372637261727632643242717461436174803150712064a9728682767685638572858653a2538253a4825382438261728052a8328732a6327632853265324271a48063b8658782767483a853a25353828672a07280528732a432403143b882b680738653a3728762b41086ba63b882b68673a8538753a2538253a3726372423140318230321043b853b78073875363a24271a6b065b0b3703170b410741053b731b7a072607274b1b071b3a0a3707120721072b5a0b571a5ba75) = box30328_26_gram230_run64 :=
  run_from_eq row30328Orientation.signs 32 64 0x614343a26382a372637261727632643242717461436174803150712064a9728682767685638572858653a2538253a4825382438261728052a8328732a6327632853265324271a48063b8658782767483a853a25353828672a07280528732a432403143b882b680738653a3728762b41086ba63b882b68673a8538753a2538253a3726372423140318230321043b853b78073875363a24271a6b065b0b3703170b410741053b731b7a072607274b1b071b3a0a3707120721072b5a0b571a5ba75 box30328_26_gram230_run0_eq (run_from_eq row30328Orientation.signs 32 32 0x614343a26382a372637261727632643242717461436174803150712064a9728682767685638572858653a2538253a4825382438261728052a8328732a6327632853265324271a48063b8658782767483a853a25353828672a07280528732a432403143b882b680738653a3728762b41086ba63b882b68673a8538753a2538253 box30328_26_gram230_run32_eq (box30328_26_gram230_run64_eq))

def box30328_26_gram230 : Tree 12 := .close 96 0x614343a26382a372637261727632643242717461436174803150712064a9728682767685638572858653a2538253a4825382438261728052a8328732a6327632853265324271a48063b8658782767483a853a25353828672a07280528732a432403143b882b680738653a3728762b41086ba63b882b68673a8538753a2538253a3726372423140318230321043b853b78073875363a24271a6b065b0b3703170b410741053b731b7a072607274b1b071b3a0a3707120721072b5a0b571a5ba75
private theorem box30328_26_gram230_checked : box30328_26_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram222_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram230_run (by decide +kernel)

def box30328_26_gram222 : Tree 12 := .split 2 0xa172b271 5 7 (-198587027290023) box30328_26_gram223 box30328_26_gram230
private theorem box30328_26_gram222_checked : box30328_26_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram216_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram222_run box30328_26_gram222_left_eq box30328_26_gram222_right_eq box30328_26_gram223_checked box30328_26_gram230_checked

def box30328_26_gram216 : Tree 12 := .split 54 0xa05172b571a5a172b052b27171b072a072b5a0b571a5b0a5a172b052b271a05171b072a072b5a0b571a5b0a5a172b052b27171b072a0b052b271a05172a072b571a5b0a5a172b271a05171b072a072b5a0b571a5a172b052b27171b072a031204210a0b5b0a5b052a0512150 0 7 (84273847033508) box30328_26_gram217 box30328_26_gram222
theorem box30328_26_gram216_checked : box30328_26_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram215_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram216_run box30328_26_gram216_left_eq box30328_26_gram216_right_eq box30328_26_gram217_checked box30328_26_gram222_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
