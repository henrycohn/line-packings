module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

/-! # Gram checks for row 30328 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_15_gram348_run : box30328_15_gram347_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram347_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram347_left

private def box30328_15_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram347_left 0 0 0 7 (137347822306155) false).map Grid.toRows)
private def box30328_15_gram348_left : Option (Grid 12) := box30328_15_gram348_leftRows.map Grid.ofRows
private theorem box30328_15_gram348_left_eq : splitChild? row30328Orientation.signs box30328_15_gram347_left 0 0 0 7 (137347822306155) false = box30328_15_gram348_left := by decide +kernel

private def box30328_15_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram347_left 0 0 0 7 (137347822306155) true).map Grid.toRows)
private def box30328_15_gram348_right : Option (Grid 12) := box30328_15_gram348_rightRows.map Grid.ofRows
private theorem box30328_15_gram348_right_eq : splitChild? row30328Orientation.signs box30328_15_gram347_left 0 0 0 7 (137347822306155) true = box30328_15_gram348_right := by decide +kernel

private theorem box30328_15_gram349_run : box30328_15_gram348_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram348_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram348_left

private def box30328_15_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram348_left 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram349_left : Option (Grid 12) := box30328_15_gram349_leftRows.map Grid.ofRows
private theorem box30328_15_gram349_left_eq : splitChild? row30328Orientation.signs box30328_15_gram348_left 0 0 5 7 (-141590663774112) false = box30328_15_gram349_left := by decide +kernel

private def box30328_15_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram348_left 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram349_right : Option (Grid 12) := box30328_15_gram349_rightRows.map Grid.ofRows
private theorem box30328_15_gram349_right_eq : splitChild? row30328Orientation.signs box30328_15_gram348_left 0 0 5 7 (-141590663774112) true = box30328_15_gram349_right := by decide +kernel

private def box30328_15_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram349_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_15_gram350_run0 : Option (Grid 12) := box30328_15_gram350_run0Rows.map Grid.ofRows
private theorem box30328_15_gram350_run0_eq : (box30328_15_gram349_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_15_gram350_run0 := by decide +kernel

private theorem box30328_15_gram350_run : box30328_15_gram349_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_15_gram350_run0 :=
  box30328_15_gram350_run0_eq

private def box30328_15_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram350_run0 0 0 0 5 (125781897624851) false).map Grid.toRows)
private def box30328_15_gram350_left : Option (Grid 12) := box30328_15_gram350_leftRows.map Grid.ofRows
private theorem box30328_15_gram350_left_eq : splitChild? row30328Orientation.signs box30328_15_gram350_run0 0 0 0 5 (125781897624851) false = box30328_15_gram350_left := by decide +kernel

private def box30328_15_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram350_run0 0 0 0 5 (125781897624851) true).map Grid.toRows)
private def box30328_15_gram350_right : Option (Grid 12) := box30328_15_gram350_rightRows.map Grid.ofRows
private theorem box30328_15_gram350_right_eq : splitChild? row30328Orientation.signs box30328_15_gram350_run0 0 0 0 5 (125781897624851) true = box30328_15_gram350_right := by decide +kernel

private def box30328_15_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram350_left.bind (run row30328Orientation.signs 8 0x71a5a1b772a071203120a0b5b0522150))).map Grid.toRows)
private def box30328_15_gram351_run0 : Option (Grid 12) := box30328_15_gram351_run0Rows.map Grid.ofRows
private theorem box30328_15_gram351_run0_eq : (box30328_15_gram350_left.bind (run row30328Orientation.signs 8 0x71a5a1b772a071203120a0b5b0522150)) = box30328_15_gram351_run0 := by decide +kernel

private theorem box30328_15_gram351_run : box30328_15_gram350_left.bind (run row30328Orientation.signs 8 0x71a5a1b772a071203120a0b5b0522150) = box30328_15_gram351_run0 :=
  box30328_15_gram351_run0_eq

private def box30328_15_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram351_run0 0 0 0 7 (125781897624851) false).map Grid.toRows)
private def box30328_15_gram351_left : Option (Grid 12) := box30328_15_gram351_leftRows.map Grid.ofRows
private theorem box30328_15_gram351_left_eq : splitChild? row30328Orientation.signs box30328_15_gram351_run0 0 0 0 7 (125781897624851) false = box30328_15_gram351_left := by decide +kernel

private def box30328_15_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram351_run0 0 0 0 7 (125781897624851) true).map Grid.toRows)
private def box30328_15_gram351_right : Option (Grid 12) := box30328_15_gram351_rightRows.map Grid.ofRows
private theorem box30328_15_gram351_right_eq : splitChild? row30328Orientation.signs box30328_15_gram351_run0 0 0 0 7 (125781897624851) true = box30328_15_gram351_right := by decide +kernel

private def box30328_15_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram351_left.bind (run row30328Orientation.signs 32 0x8753876272515370865071507130531053b782b6825380533170865082305320b310b210321053b731726072b3a032707210b1a571a5a175b073b3a26572a372a172a072b052b271327071207210))).map Grid.toRows)
private def box30328_15_gram352_run0 : Option (Grid 12) := box30328_15_gram352_run0Rows.map Grid.ofRows
private theorem box30328_15_gram352_run0_eq : (box30328_15_gram351_left.bind (run row30328Orientation.signs 32 0x8753876272515370865071507130531053b782b6825380533170865082305320b310b210321053b731726072b3a032707210b1a571a5a175b073b3a26572a372a172a072b052b271327071207210)) = box30328_15_gram352_run0 := by decide +kernel

private def box30328_15_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram352_run0.bind (run row30328Orientation.signs 7 0x8753876272515370865071507130))).map Grid.toRows)
private def box30328_15_gram352_run32 : Option (Grid 12) := box30328_15_gram352_run32Rows.map Grid.ofRows
private theorem box30328_15_gram352_run32_eq : (box30328_15_gram352_run0.bind (run row30328Orientation.signs 7 0x8753876272515370865071507130)) = box30328_15_gram352_run32 := by decide +kernel

private theorem box30328_15_gram352_run : box30328_15_gram351_left.bind (run row30328Orientation.signs 39 0x8753876272515370865071507130531053b782b6825380533170865082305320b310b210321053b731726072b3a032707210b1a571a5a175b073b3a26572a372a172a072b052b271327071207210) = box30328_15_gram352_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x8753876272515370865071507130531053b782b6825380533170865082305320b310b210321053b731726072b3a032707210b1a571a5a175b073b3a26572a372a172a072b052b271327071207210 box30328_15_gram352_run0_eq (box30328_15_gram352_run32_eq)

def box30328_15_gram352 : Tree 12 := .close 39 0x8753876272515370865071507130531053b782b6825380533170865082305320b310b210321053b731726072b3a032707210b1a571a5a175b073b3a26572a372a172a072b052b271327071207210
private theorem box30328_15_gram352_checked : box30328_15_gram352.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram351_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram352_run (by decide +kernel)

private def box30328_15_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram351_right.bind (run row30328Orientation.signs 32 0x856363727632653265b05310321063b853b7b073607265a0b3a072a03170865031b7b3a5b1a571a5a175a372a172a0726072b05272a053207120b21053b7b073a0738073b3a26572a372a07232707230))).map Grid.toRows)
private def box30328_15_gram353_run0 : Option (Grid 12) := box30328_15_gram353_run0Rows.map Grid.ofRows
private theorem box30328_15_gram353_run0_eq : (box30328_15_gram351_right.bind (run row30328Orientation.signs 32 0x856363727632653265b05310321063b853b7b073607265a0b3a072a03170865031b7b3a5b1a571a5a175a372a172a0726072b05272a053207120b21053b7b073a0738073b3a26572a372a07232707230)) = box30328_15_gram353_run0 := by decide +kernel

private def box30328_15_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram353_run0.bind (run row30328Orientation.signs 8 0x856363727632653265b05310321063b8))).map Grid.toRows)
private def box30328_15_gram353_run32 : Option (Grid 12) := box30328_15_gram353_run32Rows.map Grid.ofRows
private theorem box30328_15_gram353_run32_eq : (box30328_15_gram353_run0.bind (run row30328Orientation.signs 8 0x856363727632653265b05310321063b8)) = box30328_15_gram353_run32 := by decide +kernel

private theorem box30328_15_gram353_run : box30328_15_gram351_right.bind (run row30328Orientation.signs 40 0x856363727632653265b05310321063b853b7b073607265a0b3a072a03170865031b7b3a5b1a571a5a175a372a172a0726072b05272a053207120b21053b7b073a0738073b3a26572a372a07232707230) = box30328_15_gram353_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x856363727632653265b05310321063b853b7b073607265a0b3a072a03170865031b7b3a5b1a571a5a175a372a172a0726072b05272a053207120b21053b7b073a0738073b3a26572a372a07232707230 box30328_15_gram353_run0_eq (box30328_15_gram353_run32_eq)

def box30328_15_gram353 : Tree 12 := .close 40 0x856363727632653265b05310321063b853b7b073607265a0b3a072a03170865031b7b3a5b1a571a5a175a372a172a0726072b05272a053207120b21053b7b073a0738073b3a26572a372a07232707230
private theorem box30328_15_gram353_checked : box30328_15_gram353.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram351_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram353_run (by decide +kernel)

def box30328_15_gram351 : Tree 12 := .split 8 0x71a5a1b772a071203120a0b5b0522150 0 7 (125781897624851) box30328_15_gram352 box30328_15_gram353
private theorem box30328_15_gram351_checked : box30328_15_gram351.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram350_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram351_run box30328_15_gram351_left_eq box30328_15_gram351_right_eq box30328_15_gram352_checked box30328_15_gram353_checked

private def box30328_15_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram350_right.bind (run row30328Orientation.signs 7 0x72a03120b210a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_15_gram354_run0 : Option (Grid 12) := box30328_15_gram354_run0Rows.map Grid.ofRows
private theorem box30328_15_gram354_run0_eq : (box30328_15_gram350_right.bind (run row30328Orientation.signs 7 0x72a03120b210a0b5b0a5b0522150)) = box30328_15_gram354_run0 := by decide +kernel

private theorem box30328_15_gram354_run : box30328_15_gram350_right.bind (run row30328Orientation.signs 7 0x72a03120b210a0b5b0a5b0522150) = box30328_15_gram354_run0 :=
  box30328_15_gram354_run0_eq

private def box30328_15_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram354_run0 0 0 0 7 (125781897624851) false).map Grid.toRows)
private def box30328_15_gram354_left : Option (Grid 12) := box30328_15_gram354_leftRows.map Grid.ofRows
private theorem box30328_15_gram354_left_eq : splitChild? row30328Orientation.signs box30328_15_gram354_run0 0 0 0 7 (125781897624851) false = box30328_15_gram354_left := by decide +kernel

private def box30328_15_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram354_run0 0 0 0 7 (125781897624851) true).map Grid.toRows)
private def box30328_15_gram354_right : Option (Grid 12) := box30328_15_gram354_rightRows.map Grid.ofRows
private theorem box30328_15_gram354_right_eq : splitChild? row30328Orientation.signs box30328_15_gram354_run0 0 0 0 7 (125781897624851) true = box30328_15_gram354_right := by decide +kernel

private def box30328_15_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram354_left.bind (run row30328Orientation.signs 32 0x82b6b2656583865365b0865063b865a38673807387538253a372637260725310321053b7b07372a0b37031708230b310b0733172a072b052b271a051b3a03270721071a5a372a172a072b05272a032707120))).map Grid.toRows)
private def box30328_15_gram355_run0 : Option (Grid 12) := box30328_15_gram355_run0Rows.map Grid.ofRows
private theorem box30328_15_gram355_run0_eq : (box30328_15_gram354_left.bind (run row30328Orientation.signs 32 0x82b6b2656583865365b0865063b865a38673807387538253a372637260725310321053b7b07372a0b37031708230b310b0733172a072b052b271a051b3a03270721071a5a372a172a072b05272a032707120)) = box30328_15_gram355_run0 := by decide +kernel

private def box30328_15_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram355_run0.bind (run row30328Orientation.signs 9 0x82b6b2656583865365b0865063b865a38673))).map Grid.toRows)
private def box30328_15_gram355_run32 : Option (Grid 12) := box30328_15_gram355_run32Rows.map Grid.ofRows
private theorem box30328_15_gram355_run32_eq : (box30328_15_gram355_run0.bind (run row30328Orientation.signs 9 0x82b6b2656583865365b0865063b865a38673)) = box30328_15_gram355_run32 := by decide +kernel

private theorem box30328_15_gram355_run : box30328_15_gram354_left.bind (run row30328Orientation.signs 41 0x82b6b2656583865365b0865063b865a38673807387538253a372637260725310321053b7b07372a0b37031708230b310b0733172a072b052b271a051b3a03270721071a5a372a172a072b05272a032707120) = box30328_15_gram355_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x82b6b2656583865365b0865063b865a38673807387538253a372637260725310321053b7b07372a0b37031708230b310b0733172a072b052b271a051b3a03270721071a5a372a172a072b05272a032707120 box30328_15_gram355_run0_eq (box30328_15_gram355_run32_eq)

def box30328_15_gram355 : Tree 12 := .close 41 0x82b6b2656583865365b0865063b865a38673807387538253a372637260725310321053b7b07372a0b37031708230b310b0733172a072b052b271a051b3a03270721071a5a372a172a072b05272a032707120
private theorem box30328_15_gram355_checked : box30328_15_gram355.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram354_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram355_run (by decide +kernel)

private def box30328_15_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram354_right.bind (run row30328Orientation.signs 32 0x82b6b2656583865382536372653282305310b210321063b853b7b0736372317265a0b3a072a032a0865071a56572a372a172a0726072b052b27172a07120a0738073a07232707230))).map Grid.toRows)
private def box30328_15_gram356_run0 : Option (Grid 12) := box30328_15_gram356_run0Rows.map Grid.ofRows
private theorem box30328_15_gram356_run0_eq : (box30328_15_gram354_right.bind (run row30328Orientation.signs 32 0x82b6b2656583865382536372653282305310b210321063b853b7b0736372317265a0b3a072a032a0865071a56572a372a172a0726072b052b27172a07120a0738073a07232707230)) = box30328_15_gram356_run0 := by decide +kernel

private def box30328_15_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram356_run0.bind (run row30328Orientation.signs 4 0x82b6b26565838653))).map Grid.toRows)
private def box30328_15_gram356_run32 : Option (Grid 12) := box30328_15_gram356_run32Rows.map Grid.ofRows
private theorem box30328_15_gram356_run32_eq : (box30328_15_gram356_run0.bind (run row30328Orientation.signs 4 0x82b6b26565838653)) = box30328_15_gram356_run32 := by decide +kernel

private theorem box30328_15_gram356_run : box30328_15_gram354_right.bind (run row30328Orientation.signs 36 0x82b6b2656583865382536372653282305310b210321063b853b7b0736372317265a0b3a072a032a0865071a56572a372a172a0726072b052b27172a07120a0738073a07232707230) = box30328_15_gram356_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x82b6b2656583865382536372653282305310b210321063b853b7b0736372317265a0b3a072a032a0865071a56572a372a172a0726072b052b27172a07120a0738073a07232707230 box30328_15_gram356_run0_eq (box30328_15_gram356_run32_eq)

def box30328_15_gram356 : Tree 12 := .close 36 0x82b6b2656583865382536372653282305310b210321063b853b7b0736372317265a0b3a072a032a0865071a56572a372a172a0726072b052b27172a07120a0738073a07232707230
private theorem box30328_15_gram356_checked : box30328_15_gram356.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram354_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram356_run (by decide +kernel)

def box30328_15_gram354 : Tree 12 := .split 7 0x72a03120b210a0b5b0a5b0522150 0 7 (125781897624851) box30328_15_gram355 box30328_15_gram356
private theorem box30328_15_gram354_checked : box30328_15_gram354.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram350_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram354_run box30328_15_gram354_left_eq box30328_15_gram354_right_eq box30328_15_gram355_checked box30328_15_gram356_checked

def box30328_15_gram350 : Tree 12 := .split 2 0xb2a5ba75 0 5 (125781897624851) box30328_15_gram351 box30328_15_gram354
private theorem box30328_15_gram350_checked : box30328_15_gram350.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram349_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram350_run box30328_15_gram350_left_eq box30328_15_gram350_right_eq box30328_15_gram351_checked box30328_15_gram354_checked

private def box30328_15_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram349_right.bind (run row30328Orientation.signs 19 0xa37272a03270a07272a0a07272a0a07272a0a07272a0a07272a065a7b3a7b0a787b5ba75a072))).map Grid.toRows)
private def box30328_15_gram357_run0 : Option (Grid 12) := box30328_15_gram357_run0Rows.map Grid.ofRows
private theorem box30328_15_gram357_run0_eq : (box30328_15_gram349_right.bind (run row30328Orientation.signs 19 0xa37272a03270a07272a0a07272a0a07272a0a07272a0a07272a065a7b3a7b0a787b5ba75a072)) = box30328_15_gram357_run0 := by decide +kernel

private theorem box30328_15_gram357_run : box30328_15_gram349_right.bind (run row30328Orientation.signs 19 0xa37272a03270a07272a0a07272a0a07272a0a07272a0a07272a065a7b3a7b0a787b5ba75a072) = box30328_15_gram357_run0 :=
  box30328_15_gram357_run0_eq

private def box30328_15_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram357_run0 0 0 0 5 (125781897624851) false).map Grid.toRows)
private def box30328_15_gram357_left : Option (Grid 12) := box30328_15_gram357_leftRows.map Grid.ofRows
private theorem box30328_15_gram357_left_eq : splitChild? row30328Orientation.signs box30328_15_gram357_run0 0 0 0 5 (125781897624851) false = box30328_15_gram357_left := by decide +kernel

private def box30328_15_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram357_run0 0 0 0 5 (125781897624851) true).map Grid.toRows)
private def box30328_15_gram357_right : Option (Grid 12) := box30328_15_gram357_rightRows.map Grid.ofRows
private theorem box30328_15_gram357_right_eq : splitChild? row30328Orientation.signs box30328_15_gram357_run0 0 0 0 5 (125781897624851) true = box30328_15_gram357_right := by decide +kernel

private def box30328_15_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram357_left.bind (run row30328Orientation.signs 32 0x65838563865365726372763272515370715071305310321063b853a786756572a3723172b3a032707210b0a771a5a372a05172a032a0a1b7a0b7b05271203120b2102150))).map Grid.toRows)
private def box30328_15_gram358_run0 : Option (Grid 12) := box30328_15_gram358_run0Rows.map Grid.ofRows
private theorem box30328_15_gram358_run0_eq : (box30328_15_gram357_left.bind (run row30328Orientation.signs 32 0x65838563865365726372763272515370715071305310321063b853a786756572a3723172b3a032707210b0a771a5a372a05172a032a0a1b7a0b7b05271203120b2102150)) = box30328_15_gram358_run0 := by decide +kernel

private def box30328_15_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram358_run0.bind (run row30328Orientation.signs 2 0x65838563))).map Grid.toRows)
private def box30328_15_gram358_run32 : Option (Grid 12) := box30328_15_gram358_run32Rows.map Grid.ofRows
private theorem box30328_15_gram358_run32_eq : (box30328_15_gram358_run0.bind (run row30328Orientation.signs 2 0x65838563)) = box30328_15_gram358_run32 := by decide +kernel

private theorem box30328_15_gram358_run : box30328_15_gram357_left.bind (run row30328Orientation.signs 34 0x65838563865365726372763272515370715071305310321063b853a786756572a3723172b3a032707210b0a771a5a372a05172a032a0a1b7a0b7b05271203120b2102150) = box30328_15_gram358_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x65838563865365726372763272515370715071305310321063b853a786756572a3723172b3a032707210b0a771a5a372a05172a032a0a1b7a0b7b05271203120b2102150 box30328_15_gram358_run0_eq (box30328_15_gram358_run32_eq)

def box30328_15_gram358 : Tree 12 := .close 34 0x65838563865365726372763272515370715071305310321063b853a786756572a3723172b3a032707210b0a771a5a372a05172a032a0a1b7a0b7b05271203120b2102150
private theorem box30328_15_gram358_checked : box30328_15_gram358.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram357_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram358_run (by decide +kernel)

private def box30328_15_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram357_right.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b5b05271203120b2102150))).map Grid.toRows)
private def box30328_15_gram359_run0 : Option (Grid 12) := box30328_15_gram359_run0Rows.map Grid.ofRows
private theorem box30328_15_gram359_run0_eq : (box30328_15_gram357_right.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b5b05271203120b2102150)) = box30328_15_gram359_run0 := by decide +kernel

private theorem box30328_15_gram359_run : box30328_15_gram357_right.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b5b05271203120b2102150) = box30328_15_gram359_run0 :=
  box30328_15_gram359_run0_eq

private def box30328_15_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram359_run0 0 0 0 7 (125781897624851) false).map Grid.toRows)
private def box30328_15_gram359_left : Option (Grid 12) := box30328_15_gram359_leftRows.map Grid.ofRows
private theorem box30328_15_gram359_left_eq : splitChild? row30328Orientation.signs box30328_15_gram359_run0 0 0 0 7 (125781897624851) false = box30328_15_gram359_left := by decide +kernel

private def box30328_15_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram359_run0 0 0 0 7 (125781897624851) true).map Grid.toRows)
private def box30328_15_gram359_right : Option (Grid 12) := box30328_15_gram359_rightRows.map Grid.ofRows
private theorem box30328_15_gram359_right_eq : splitChild? row30328Orientation.signs box30328_15_gram359_run0 0 0 0 7 (125781897624851) true = box30328_15_gram359_right := by decide +kernel

private def box30328_15_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram359_left.bind (run row30328Orientation.signs 3 0x517071507120))).map Grid.toRows)
private def box30328_15_gram360_run0 : Option (Grid 12) := box30328_15_gram360_run0Rows.map Grid.ofRows
private theorem box30328_15_gram360_run0_eq : (box30328_15_gram359_left.bind (run row30328Orientation.signs 3 0x517071507120)) = box30328_15_gram360_run0 := by decide +kernel

private theorem box30328_15_gram360_run : box30328_15_gram359_left.bind (run row30328Orientation.signs 3 0x517071507120) = box30328_15_gram360_run0 :=
  box30328_15_gram360_run0_eq

def box30328_15_gram360 : Tree 12 := .close 3 0x517071507120
private theorem box30328_15_gram360_checked : box30328_15_gram360.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram359_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram360_run (by decide +kernel)

private def box30328_15_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram359_right.bind (run row30328Orientation.signs 28 0x85638653637265325310321063b853b731b7b3a5b1a571a5a175a372a17272a086507120531053a7a073807365723172a072607232707230))).map Grid.toRows)
private def box30328_15_gram361_run0 : Option (Grid 12) := box30328_15_gram361_run0Rows.map Grid.ofRows
private theorem box30328_15_gram361_run0_eq : (box30328_15_gram359_right.bind (run row30328Orientation.signs 28 0x85638653637265325310321063b853b731b7b3a5b1a571a5a175a372a17272a086507120531053a7a073807365723172a072607232707230)) = box30328_15_gram361_run0 := by decide +kernel

private theorem box30328_15_gram361_run : box30328_15_gram359_right.bind (run row30328Orientation.signs 28 0x85638653637265325310321063b853b731b7b3a5b1a571a5a175a372a17272a086507120531053a7a073807365723172a072607232707230) = box30328_15_gram361_run0 :=
  box30328_15_gram361_run0_eq

def box30328_15_gram361 : Tree 12 := .close 28 0x85638653637265325310321063b853b731b7b3a5b1a571a5a175a372a17272a086507120531053a7a073807365723172a072607232707230
private theorem box30328_15_gram361_checked : box30328_15_gram361.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram359_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram361_run (by decide +kernel)

def box30328_15_gram359 : Tree 12 := .split 9 0x71a572a0a1b7a0b5b05271203120b2102150 0 7 (125781897624851) box30328_15_gram360 box30328_15_gram361
private theorem box30328_15_gram359_checked : box30328_15_gram359.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram357_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram359_run box30328_15_gram359_left_eq box30328_15_gram359_right_eq box30328_15_gram360_checked box30328_15_gram361_checked

def box30328_15_gram357 : Tree 12 := .split 19 0xa37272a03270a07272a0a07272a0a07272a0a07272a0a07272a065a7b3a7b0a787b5ba75a072 0 5 (125781897624851) box30328_15_gram358 box30328_15_gram359
private theorem box30328_15_gram357_checked : box30328_15_gram357.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram349_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram357_run box30328_15_gram357_left_eq box30328_15_gram357_right_eq box30328_15_gram358_checked box30328_15_gram359_checked

def box30328_15_gram349 : Tree 12 := .split 0 0x0 5 7 (-141590663774112) box30328_15_gram350 box30328_15_gram357
private theorem box30328_15_gram349_checked : box30328_15_gram349.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram348_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram349_run box30328_15_gram349_left_eq box30328_15_gram349_right_eq box30328_15_gram350_checked box30328_15_gram357_checked

private def box30328_15_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram348_right.bind (run row30328Orientation.signs 18 0xa07272a0a07272a0a07272a0a07272a0a07272a6a672637272a6a0738073a67232707230))).map Grid.toRows)
private def box30328_15_gram362_run0 : Option (Grid 12) := box30328_15_gram362_run0Rows.map Grid.ofRows
private theorem box30328_15_gram362_run0_eq : (box30328_15_gram348_right.bind (run row30328Orientation.signs 18 0xa07272a0a07272a0a07272a0a07272a0a07272a6a672637272a6a0738073a67232707230)) = box30328_15_gram362_run0 := by decide +kernel

private theorem box30328_15_gram362_run : box30328_15_gram348_right.bind (run row30328Orientation.signs 18 0xa07272a0a07272a0a07272a0a07272a0a07272a6a672637272a6a0738073a67232707230) = box30328_15_gram362_run0 :=
  box30328_15_gram362_run0_eq

private def box30328_15_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram362_run0 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram362_left : Option (Grid 12) := box30328_15_gram362_leftRows.map Grid.ofRows
private theorem box30328_15_gram362_left_eq : splitChild? row30328Orientation.signs box30328_15_gram362_run0 0 0 5 7 (-141590663774112) false = box30328_15_gram362_left := by decide +kernel

private def box30328_15_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram362_run0 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram362_right : Option (Grid 12) := box30328_15_gram362_rightRows.map Grid.ofRows
private theorem box30328_15_gram362_right_eq : splitChild? row30328Orientation.signs box30328_15_gram362_run0 0 0 5 7 (-141590663774112) true = box30328_15_gram362_right := by decide +kernel

private def box30328_15_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram362_left.bind (run row30328Orientation.signs 32 0x65206587876560738763637087307630652063b880b6607386536052b3a0637086506520532063b853b760736572a372a072b052b3a0b2a072a063703270865063b8b073a372a072b0526052b3a0b2a072a086506572a372a072b052605272a03270b2a7b2a5b0a5ba756572a07272a0))).map Grid.toRows)
private def box30328_15_gram363_run0 : Option (Grid 12) := box30328_15_gram363_run0Rows.map Grid.ofRows
private theorem box30328_15_gram363_run0_eq : (box30328_15_gram362_left.bind (run row30328Orientation.signs 32 0x65206587876560738763637087307630652063b880b6607386536052b3a0637086506520532063b853b760736572a372a072b052b3a0b2a072a063703270865063b8b073a372a072b0526052b3a0b2a072a086506572a372a072b052605272a03270b2a7b2a5b0a5ba756572a07272a0)) = box30328_15_gram363_run0 := by decide +kernel

private def box30328_15_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram363_run0.bind (run row30328Orientation.signs 24 0x65206587876560738763637087307630652063b880b6607386536052b3a0637086506520532063b853b760736572a372))).map Grid.toRows)
private def box30328_15_gram363_run32 : Option (Grid 12) := box30328_15_gram363_run32Rows.map Grid.ofRows
private theorem box30328_15_gram363_run32_eq : (box30328_15_gram363_run0.bind (run row30328Orientation.signs 24 0x65206587876560738763637087307630652063b880b6607386536052b3a0637086506520532063b853b760736572a372)) = box30328_15_gram363_run32 := by decide +kernel

private theorem box30328_15_gram363_run : box30328_15_gram362_left.bind (run row30328Orientation.signs 56 0x65206587876560738763637087307630652063b880b6607386536052b3a0637086506520532063b853b760736572a372a072b052b3a0b2a072a063703270865063b8b073a372a072b0526052b3a0b2a072a086506572a372a072b052605272a03270b2a7b2a5b0a5ba756572a07272a0) = box30328_15_gram363_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x65206587876560738763637087307630652063b880b6607386536052b3a0637086506520532063b853b760736572a372a072b052b3a0b2a072a063703270865063b8b073a372a072b0526052b3a0b2a072a086506572a372a072b052605272a03270b2a7b2a5b0a5ba756572a07272a0 box30328_15_gram363_run0_eq (box30328_15_gram363_run32_eq)

def box30328_15_gram363 : Tree 12 := .close 56 0x65206587876560738763637087307630652063b880b6607386536052b3a0637086506520532063b853b760736572a372a072b052b3a0b2a072a063703270865063b8b073a372a072b0526052b3a0b2a072a086506572a372a072b052605272a03270b2a7b2a5b0a5ba756572a07272a0
private theorem box30328_15_gram363_checked : box30328_15_gram363.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram362_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram363_run (by decide +kernel)

private def box30328_15_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram362_right.bind (run row30328Orientation.signs 32 0x873232707260762082b686758765b265607387307620652063b8607380528650652063b882b6b2a6b3a56073865082508230532063b8b3a58073a37272a0637032708650532065a7b3a753a7b2a787b5ba75a6726572a372a072607272a03270))).map Grid.toRows)
private def box30328_15_gram364_run0 : Option (Grid 12) := box30328_15_gram364_run0Rows.map Grid.ofRows
private theorem box30328_15_gram364_run0_eq : (box30328_15_gram362_right.bind (run row30328Orientation.signs 32 0x873232707260762082b686758765b265607387307620652063b8607380528650652063b882b6b2a6b3a56073865082508230532063b8b3a58073a37272a0637032708650532065a7b3a753a7b2a787b5ba75a6726572a372a072607272a03270)) = box30328_15_gram364_run0 := by decide +kernel

private def box30328_15_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram364_run0.bind (run row30328Orientation.signs 16 0x873232707260762082b686758765b265607387307620652063b8607380528650))).map Grid.toRows)
private def box30328_15_gram364_run32 : Option (Grid 12) := box30328_15_gram364_run32Rows.map Grid.ofRows
private theorem box30328_15_gram364_run32_eq : (box30328_15_gram364_run0.bind (run row30328Orientation.signs 16 0x873232707260762082b686758765b265607387307620652063b8607380528650)) = box30328_15_gram364_run32 := by decide +kernel

private theorem box30328_15_gram364_run : box30328_15_gram362_right.bind (run row30328Orientation.signs 48 0x873232707260762082b686758765b265607387307620652063b8607380528650652063b882b6b2a6b3a56073865082508230532063b8b3a58073a37272a0637032708650532065a7b3a753a7b2a787b5ba75a6726572a372a072607272a03270) = box30328_15_gram364_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x873232707260762082b686758765b265607387307620652063b8607380528650652063b882b6b2a6b3a56073865082508230532063b8b3a58073a37272a0637032708650532065a7b3a753a7b2a787b5ba75a6726572a372a072607272a03270 box30328_15_gram364_run0_eq (box30328_15_gram364_run32_eq)

def box30328_15_gram364 : Tree 12 := .close 48 0x873232707260762082b686758765b265607387307620652063b8607380528650652063b882b6b2a6b3a56073865082508230532063b8b3a58073a37272a0637032708650532065a7b3a753a7b2a787b5ba75a6726572a372a072607272a03270
private theorem box30328_15_gram364_checked : box30328_15_gram364.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram362_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram364_run (by decide +kernel)

def box30328_15_gram362 : Tree 12 := .split 18 0xa07272a0a07272a0a07272a0a07272a0a07272a6a672637272a6a0738073a67232707230 5 7 (-141590663774112) box30328_15_gram363 box30328_15_gram364
private theorem box30328_15_gram362_checked : box30328_15_gram362.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram348_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram362_run box30328_15_gram362_left_eq box30328_15_gram362_right_eq box30328_15_gram363_checked box30328_15_gram364_checked

def box30328_15_gram348 : Tree 12 := .split 0 0x0 0 7 (137347822306155) box30328_15_gram349 box30328_15_gram362
theorem box30328_15_gram348_checked : box30328_15_gram348.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram347_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram348_run box30328_15_gram348_left_eq box30328_15_gram348_right_eq box30328_15_gram349_checked box30328_15_gram362_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
