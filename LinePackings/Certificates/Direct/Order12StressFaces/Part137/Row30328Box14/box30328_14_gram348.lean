module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_14_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram347_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_14_gram348_run0 : Option (Grid 12) := box30328_14_gram348_run0Rows.map Grid.ofRows
private theorem box30328_14_gram348_run0_eq : (box30328_14_gram347_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_14_gram348_run0 := by decide +kernel

private theorem box30328_14_gram348_run : box30328_14_gram347_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_14_gram348_run0 :=
  box30328_14_gram348_run0_eq

private def box30328_14_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram348_run0 0 0 0 7 (137029133327610) false).map Grid.toRows)
private def box30328_14_gram348_left : Option (Grid 12) := box30328_14_gram348_leftRows.map Grid.ofRows
private theorem box30328_14_gram348_left_eq : splitChild? row30328Orientation.signs box30328_14_gram348_run0 0 0 0 7 (137029133327610) false = box30328_14_gram348_left := by decide +kernel

private def box30328_14_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram348_run0 0 0 0 7 (137029133327610) true).map Grid.toRows)
private def box30328_14_gram348_right : Option (Grid 12) := box30328_14_gram348_rightRows.map Grid.ofRows
private theorem box30328_14_gram348_right_eq : splitChild? row30328Orientation.signs box30328_14_gram348_run0 0 0 0 7 (137029133327610) true = box30328_14_gram348_right := by decide +kernel

private theorem box30328_14_gram349_run : box30328_14_gram348_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram348_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram348_left

private def box30328_14_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram348_left 0 0 5 7 (-141073294250229) false).map Grid.toRows)
private def box30328_14_gram349_left : Option (Grid 12) := box30328_14_gram349_leftRows.map Grid.ofRows
private theorem box30328_14_gram349_left_eq : splitChild? row30328Orientation.signs box30328_14_gram348_left 0 0 5 7 (-141073294250229) false = box30328_14_gram349_left := by decide +kernel

private def box30328_14_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram348_left 0 0 5 7 (-141073294250229) true).map Grid.toRows)
private def box30328_14_gram349_right : Option (Grid 12) := box30328_14_gram349_rightRows.map Grid.ofRows
private theorem box30328_14_gram349_right_eq : splitChild? row30328Orientation.signs box30328_14_gram348_left 0 0 5 7 (-141073294250229) true = box30328_14_gram349_right := by decide +kernel

private def box30328_14_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram349_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram350_run0 : Option (Grid 12) := box30328_14_gram350_run0Rows.map Grid.ofRows
private theorem box30328_14_gram350_run0_eq : (box30328_14_gram349_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_14_gram350_run0 := by decide +kernel

private theorem box30328_14_gram350_run : box30328_14_gram349_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_14_gram350_run0 :=
  box30328_14_gram350_run0_eq

private def box30328_14_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram350_run0 0 0 0 5 (125440880142127) false).map Grid.toRows)
private def box30328_14_gram350_left : Option (Grid 12) := box30328_14_gram350_leftRows.map Grid.ofRows
private theorem box30328_14_gram350_left_eq : splitChild? row30328Orientation.signs box30328_14_gram350_run0 0 0 0 5 (125440880142127) false = box30328_14_gram350_left := by decide +kernel

private def box30328_14_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram350_run0 0 0 0 5 (125440880142127) true).map Grid.toRows)
private def box30328_14_gram350_right : Option (Grid 12) := box30328_14_gram350_rightRows.map Grid.ofRows
private theorem box30328_14_gram350_right_eq : splitChild? row30328Orientation.signs box30328_14_gram350_run0 0 0 0 5 (125440880142127) true = box30328_14_gram350_right := by decide +kernel

private def box30328_14_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram350_left.bind (run row30328Orientation.signs 8 0x71a5a1b772a071203120a0b5b0522150))).map Grid.toRows)
private def box30328_14_gram351_run0 : Option (Grid 12) := box30328_14_gram351_run0Rows.map Grid.ofRows
private theorem box30328_14_gram351_run0_eq : (box30328_14_gram350_left.bind (run row30328Orientation.signs 8 0x71a5a1b772a071203120a0b5b0522150)) = box30328_14_gram351_run0 := by decide +kernel

private theorem box30328_14_gram351_run : box30328_14_gram350_left.bind (run row30328Orientation.signs 8 0x71a5a1b772a071203120a0b5b0522150) = box30328_14_gram351_run0 :=
  box30328_14_gram351_run0_eq

private def box30328_14_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram351_run0 0 0 0 7 (125440880142127) false).map Grid.toRows)
private def box30328_14_gram351_left : Option (Grid 12) := box30328_14_gram351_leftRows.map Grid.ofRows
private theorem box30328_14_gram351_left_eq : splitChild? row30328Orientation.signs box30328_14_gram351_run0 0 0 0 7 (125440880142127) false = box30328_14_gram351_left := by decide +kernel

private def box30328_14_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram351_run0 0 0 0 7 (125440880142127) true).map Grid.toRows)
private def box30328_14_gram351_right : Option (Grid 12) := box30328_14_gram351_rightRows.map Grid.ofRows
private theorem box30328_14_gram351_right_eq : splitChild? row30328Orientation.signs box30328_14_gram351_run0 0 0 0 7 (125440880142127) true = box30328_14_gram351_right := by decide +kernel

private def box30328_14_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram351_left.bind (run row30328Orientation.signs 32 0x658386536372725165b0715071305320321063b853b7b073b3a031708650721031b7b1a571a5a175b073b3a26572a372a172a0726072b052b271327071207210))).map Grid.toRows)
private def box30328_14_gram352_run0 : Option (Grid 12) := box30328_14_gram352_run0Rows.map Grid.ofRows
private theorem box30328_14_gram352_run0_eq : (box30328_14_gram351_left.bind (run row30328Orientation.signs 32 0x658386536372725165b0715071305320321063b853b7b073b3a031708650721031b7b1a571a5a175b073b3a26572a372a172a0726072b052b271327071207210)) = box30328_14_gram352_run0 := by decide +kernel

private theorem box30328_14_gram352_run : box30328_14_gram351_left.bind (run row30328Orientation.signs 32 0x658386536372725165b0715071305320321063b853b7b073b3a031708650721031b7b1a571a5a175b073b3a26572a372a172a0726072b052b271327071207210) = box30328_14_gram352_run0 :=
  box30328_14_gram352_run0_eq

def box30328_14_gram352 : Tree 12 := .close 32 0x658386536372725165b0715071305320321063b853b7b073b3a031708650721031b7b1a571a5a175b073b3a26572a372a172a0726072b052b271327071207210
private theorem box30328_14_gram352_checked : box30328_14_gram352.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram351_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram352_run (by decide +kernel)

private def box30328_14_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram351_right.bind (run row30328Orientation.signs 32 0x85636372653265b05310321063b853b7b073b3a03170865031b7b1a571a5a1756572a372a172a0726072b052b271b3a072a07120b073a0738073b3a2a372a07232707230))).map Grid.toRows)
private def box30328_14_gram353_run0 : Option (Grid 12) := box30328_14_gram353_run0Rows.map Grid.ofRows
private theorem box30328_14_gram353_run0_eq : (box30328_14_gram351_right.bind (run row30328Orientation.signs 32 0x85636372653265b05310321063b853b7b073b3a03170865031b7b1a571a5a1756572a372a172a0726072b052b271b3a072a07120b073a0738073b3a2a372a07232707230)) = box30328_14_gram353_run0 := by decide +kernel

private def box30328_14_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram353_run0.bind (run row30328Orientation.signs 2 0x85636372))).map Grid.toRows)
private def box30328_14_gram353_run32 : Option (Grid 12) := box30328_14_gram353_run32Rows.map Grid.ofRows
private theorem box30328_14_gram353_run32_eq : (box30328_14_gram353_run0.bind (run row30328Orientation.signs 2 0x85636372)) = box30328_14_gram353_run32 := by decide +kernel

private theorem box30328_14_gram353_run : box30328_14_gram351_right.bind (run row30328Orientation.signs 34 0x85636372653265b05310321063b853b7b073b3a03170865031b7b1a571a5a1756572a372a172a0726072b052b271b3a072a07120b073a0738073b3a2a372a07232707230) = box30328_14_gram353_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x85636372653265b05310321063b853b7b073b3a03170865031b7b1a571a5a1756572a372a172a0726072b052b271b3a072a07120b073a0738073b3a2a372a07232707230 box30328_14_gram353_run0_eq (box30328_14_gram353_run32_eq)

def box30328_14_gram353 : Tree 12 := .close 34 0x85636372653265b05310321063b853b7b073b3a03170865031b7b1a571a5a1756572a372a172a0726072b052b271b3a072a07120b073a0738073b3a2a372a07232707230
private theorem box30328_14_gram353_checked : box30328_14_gram353.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram351_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram353_run (by decide +kernel)

def box30328_14_gram351 : Tree 12 := .split 8 0x71a5a1b772a071203120a0b5b0522150 0 7 (125440880142127) box30328_14_gram352 box30328_14_gram353
private theorem box30328_14_gram351_checked : box30328_14_gram351.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram350_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram351_run box30328_14_gram351_left_eq box30328_14_gram351_right_eq box30328_14_gram352_checked box30328_14_gram353_checked

private def box30328_14_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram350_right.bind (run row30328Orientation.signs 13 0x71a5a172a0b571a5b05272a071203120b210a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_14_gram354_run0 : Option (Grid 12) := box30328_14_gram354_run0Rows.map Grid.ofRows
private theorem box30328_14_gram354_run0_eq : (box30328_14_gram350_right.bind (run row30328Orientation.signs 13 0x71a5a172a0b571a5b05272a071203120b210a0b5b0a5b0522150)) = box30328_14_gram354_run0 := by decide +kernel

private theorem box30328_14_gram354_run : box30328_14_gram350_right.bind (run row30328Orientation.signs 13 0x71a5a172a0b571a5b05272a071203120b210a0b5b0a5b0522150) = box30328_14_gram354_run0 :=
  box30328_14_gram354_run0_eq

private def box30328_14_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram354_run0 0 0 0 7 (125440880142127) false).map Grid.toRows)
private def box30328_14_gram354_left : Option (Grid 12) := box30328_14_gram354_leftRows.map Grid.ofRows
private theorem box30328_14_gram354_left_eq : splitChild? row30328Orientation.signs box30328_14_gram354_run0 0 0 0 7 (125440880142127) false = box30328_14_gram354_left := by decide +kernel

private def box30328_14_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram354_run0 0 0 0 7 (125440880142127) true).map Grid.toRows)
private def box30328_14_gram354_right : Option (Grid 12) := box30328_14_gram354_rightRows.map Grid.ofRows
private theorem box30328_14_gram354_right_eq : splitChild? row30328Orientation.signs box30328_14_gram354_run0 0 0 0 7 (125440880142127) true = box30328_14_gram354_right := by decide +kernel

private def box30328_14_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram354_left.bind (run row30328Orientation.signs 32 0xb286b2656583b273827386536372876265b072a0865063b882b665a380a3a8738673a8538753a25382536572a3726372a072607272a05320321053b7b073a253a372a07272a0b37031708230b3105310321053b73172a072b052b271b071a051b3a03270721071a5a372a172a072b052b27172a032707120))).map Grid.toRows)
private def box30328_14_gram355_run0 : Option (Grid 12) := box30328_14_gram355_run0Rows.map Grid.ofRows
private theorem box30328_14_gram355_run0_eq : (box30328_14_gram354_left.bind (run row30328Orientation.signs 32 0xb286b2656583b273827386536372876265b072a0865063b882b665a380a3a8738673a8538753a25382536572a3726372a072607272a05320321053b7b073a253a372a07272a0b37031708230b3105310321053b73172a072b052b271b071a051b3a03270721071a5a372a172a072b052b27172a032707120)) = box30328_14_gram355_run0 := by decide +kernel

private def box30328_14_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram355_run0.bind (run row30328Orientation.signs 28 0xb286b2656583b273827386536372876265b072a0865063b882b665a380a3a8738673a8538753a25382536572a3726372a072607272a05320))).map Grid.toRows)
private def box30328_14_gram355_run32 : Option (Grid 12) := box30328_14_gram355_run32Rows.map Grid.ofRows
private theorem box30328_14_gram355_run32_eq : (box30328_14_gram355_run0.bind (run row30328Orientation.signs 28 0xb286b2656583b273827386536372876265b072a0865063b882b665a380a3a8738673a8538753a25382536572a3726372a072607272a05320)) = box30328_14_gram355_run32 := by decide +kernel

private theorem box30328_14_gram355_run : box30328_14_gram354_left.bind (run row30328Orientation.signs 60 0xb286b2656583b273827386536372876265b072a0865063b882b665a380a3a8738673a8538753a25382536572a3726372a072607272a05320321053b7b073a253a372a07272a0b37031708230b3105310321053b73172a072b052b271b071a051b3a03270721071a5a372a172a072b052b27172a032707120) = box30328_14_gram355_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0xb286b2656583b273827386536372876265b072a0865063b882b665a380a3a8738673a8538753a25382536572a3726372a072607272a05320321053b7b073a253a372a07272a0b37031708230b3105310321053b73172a072b052b271b071a051b3a03270721071a5a372a172a072b052b27172a032707120 box30328_14_gram355_run0_eq (box30328_14_gram355_run32_eq)

def box30328_14_gram355 : Tree 12 := .close 60 0xb286b2656583b273827386536372876265b072a0865063b882b665a380a3a8738673a8538753a25382536572a3726372a072607272a05320321053b7b073a253a372a07272a0b37031708230b3105310321053b73172a072b052b271b071a051b3a03270721071a5a372a172a072b052b27172a032707120
private theorem box30328_14_gram355_checked : box30328_14_gram355.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram354_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram355_run (by decide +kernel)

private def box30328_14_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram354_right.bind (run row30328Orientation.signs 32 0x827676b572b58765b26565838763865382536372873265328250873082305310321063b853b782b680b6b073637231726072b052b3a0b2a072a032a0865071a5b0736572a372a172a0726072b3a072a07120a0738073a372a07232707230))).map Grid.toRows)
private def box30328_14_gram356_run0 : Option (Grid 12) := box30328_14_gram356_run0Rows.map Grid.ofRows
private theorem box30328_14_gram356_run0_eq : (box30328_14_gram354_right.bind (run row30328Orientation.signs 32 0x827676b572b58765b26565838763865382536372873265328250873082305310321063b853b782b680b6b073637231726072b052b3a0b2a072a032a0865071a5b0736572a372a172a0726072b3a072a07120a0738073a372a07232707230)) = box30328_14_gram356_run0 := by decide +kernel

private def box30328_14_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram356_run0.bind (run row30328Orientation.signs 15 0x827676b572b58765b2656583876386538253637287326532825087308230))).map Grid.toRows)
private def box30328_14_gram356_run32 : Option (Grid 12) := box30328_14_gram356_run32Rows.map Grid.ofRows
private theorem box30328_14_gram356_run32_eq : (box30328_14_gram356_run0.bind (run row30328Orientation.signs 15 0x827676b572b58765b2656583876386538253637287326532825087308230)) = box30328_14_gram356_run32 := by decide +kernel

private theorem box30328_14_gram356_run : box30328_14_gram354_right.bind (run row30328Orientation.signs 47 0x827676b572b58765b26565838763865382536372873265328250873082305310321063b853b782b680b6b073637231726072b052b3a0b2a072a032a0865071a5b0736572a372a172a0726072b3a072a07120a0738073a372a07232707230) = box30328_14_gram356_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x827676b572b58765b26565838763865382536372873265328250873082305310321063b853b782b680b6b073637231726072b052b3a0b2a072a032a0865071a5b0736572a372a172a0726072b3a072a07120a0738073a372a07232707230 box30328_14_gram356_run0_eq (box30328_14_gram356_run32_eq)

def box30328_14_gram356 : Tree 12 := .close 47 0x827676b572b58765b26565838763865382536372873265328250873082305310321063b853b782b680b6b073637231726072b052b3a0b2a072a032a0865071a5b0736572a372a172a0726072b3a072a07120a0738073a372a07232707230
private theorem box30328_14_gram356_checked : box30328_14_gram356.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram354_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram356_run (by decide +kernel)

def box30328_14_gram354 : Tree 12 := .split 13 0x71a5a172a0b571a5b05272a071203120b210a0b5b0a5b0522150 0 7 (125440880142127) box30328_14_gram355 box30328_14_gram356
private theorem box30328_14_gram354_checked : box30328_14_gram354.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram350_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram354_run box30328_14_gram354_left_eq box30328_14_gram354_right_eq box30328_14_gram355_checked box30328_14_gram356_checked

def box30328_14_gram350 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (125440880142127) box30328_14_gram351 box30328_14_gram354
private theorem box30328_14_gram350_checked : box30328_14_gram350.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram349_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram350_run box30328_14_gram350_left_eq box30328_14_gram350_right_eq box30328_14_gram351_checked box30328_14_gram354_checked

private def box30328_14_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram349_right.bind (run row30328Orientation.signs 22 0x327072a0a07272a0a07272a0a07272a0a07272a0a07272a0b21065b7a1b765a7b3a7b0a787b5ba75a0727120))).map Grid.toRows)
private def box30328_14_gram357_run0 : Option (Grid 12) := box30328_14_gram357_run0Rows.map Grid.ofRows
private theorem box30328_14_gram357_run0_eq : (box30328_14_gram349_right.bind (run row30328Orientation.signs 22 0x327072a0a07272a0a07272a0a07272a0a07272a0a07272a0b21065b7a1b765a7b3a7b0a787b5ba75a0727120)) = box30328_14_gram357_run0 := by decide +kernel

private theorem box30328_14_gram357_run : box30328_14_gram349_right.bind (run row30328Orientation.signs 22 0x327072a0a07272a0a07272a0a07272a0a07272a0a07272a0b21065b7a1b765a7b3a7b0a787b5ba75a0727120) = box30328_14_gram357_run0 :=
  box30328_14_gram357_run0_eq

private def box30328_14_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram357_run0 0 0 0 5 (125440880142127) false).map Grid.toRows)
private def box30328_14_gram357_left : Option (Grid 12) := box30328_14_gram357_leftRows.map Grid.ofRows
private theorem box30328_14_gram357_left_eq : splitChild? row30328Orientation.signs box30328_14_gram357_run0 0 0 0 5 (125440880142127) false = box30328_14_gram357_left := by decide +kernel

private def box30328_14_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram357_run0 0 0 0 5 (125440880142127) true).map Grid.toRows)
private def box30328_14_gram357_right : Option (Grid 12) := box30328_14_gram357_rightRows.map Grid.ofRows
private theorem box30328_14_gram357_right_eq : splitChild? row30328Orientation.signs box30328_14_gram357_run0 0 0 0 5 (125440880142127) true = box30328_14_gram357_right := by decide +kernel

private def box30328_14_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram357_left.bind (run row30328Orientation.signs 32 0x7632725171507130321063b831b7b3a586756572a37232a053207210b1a571a5a175a372a05172a032a0a1b7a0b753a771a5a372b05272a071203120b210a0b7b0522150))).map Grid.toRows)
private def box30328_14_gram358_run0 : Option (Grid 12) := box30328_14_gram358_run0Rows.map Grid.ofRows
private theorem box30328_14_gram358_run0_eq : (box30328_14_gram357_left.bind (run row30328Orientation.signs 32 0x7632725171507130321063b831b7b3a586756572a37232a053207210b1a571a5a175a372a05172a032a0a1b7a0b753a771a5a372b05272a071203120b210a0b7b0522150)) = box30328_14_gram358_run0 := by decide +kernel

private def box30328_14_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram358_run0.bind (run row30328Orientation.signs 2 0x76327251))).map Grid.toRows)
private def box30328_14_gram358_run32 : Option (Grid 12) := box30328_14_gram358_run32Rows.map Grid.ofRows
private theorem box30328_14_gram358_run32_eq : (box30328_14_gram358_run0.bind (run row30328Orientation.signs 2 0x76327251)) = box30328_14_gram358_run32 := by decide +kernel

private theorem box30328_14_gram358_run : box30328_14_gram357_left.bind (run row30328Orientation.signs 34 0x7632725171507130321063b831b7b3a586756572a37232a053207210b1a571a5a175a372a05172a032a0a1b7a0b753a771a5a372b05272a071203120b210a0b7b0522150) = box30328_14_gram358_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x7632725171507130321063b831b7b3a586756572a37232a053207210b1a571a5a175a372a05172a032a0a1b7a0b753a771a5a372b05272a071203120b210a0b7b0522150 box30328_14_gram358_run0_eq (box30328_14_gram358_run32_eq)

def box30328_14_gram358 : Tree 12 := .close 34 0x7632725171507130321063b831b7b3a586756572a37232a053207210b1a571a5a175a372a05172a032a0a1b7a0b753a771a5a372b05272a071203120b210a0b7b0522150
private theorem box30328_14_gram358_checked : box30328_14_gram358.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram357_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram358_run (by decide +kernel)

private def box30328_14_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram357_right.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b7b05271203120b2102150))).map Grid.toRows)
private def box30328_14_gram359_run0 : Option (Grid 12) := box30328_14_gram359_run0Rows.map Grid.ofRows
private theorem box30328_14_gram359_run0_eq : (box30328_14_gram357_right.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b7b05271203120b2102150)) = box30328_14_gram359_run0 := by decide +kernel

private theorem box30328_14_gram359_run : box30328_14_gram357_right.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b7b05271203120b2102150) = box30328_14_gram359_run0 :=
  box30328_14_gram359_run0_eq

private def box30328_14_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram359_run0 0 0 0 7 (125440880142127) false).map Grid.toRows)
private def box30328_14_gram359_left : Option (Grid 12) := box30328_14_gram359_leftRows.map Grid.ofRows
private theorem box30328_14_gram359_left_eq : splitChild? row30328Orientation.signs box30328_14_gram359_run0 0 0 0 7 (125440880142127) false = box30328_14_gram359_left := by decide +kernel

private def box30328_14_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram359_run0 0 0 0 7 (125440880142127) true).map Grid.toRows)
private def box30328_14_gram359_right : Option (Grid 12) := box30328_14_gram359_rightRows.map Grid.ofRows
private theorem box30328_14_gram359_right_eq : splitChild? row30328Orientation.signs box30328_14_gram359_run0 0 0 0 7 (125440880142127) true = box30328_14_gram359_right := by decide +kernel

private def box30328_14_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram359_left.bind (run row30328Orientation.signs 3 0x517071507120))).map Grid.toRows)
private def box30328_14_gram360_run0 : Option (Grid 12) := box30328_14_gram360_run0Rows.map Grid.ofRows
private theorem box30328_14_gram360_run0_eq : (box30328_14_gram359_left.bind (run row30328Orientation.signs 3 0x517071507120)) = box30328_14_gram360_run0 := by decide +kernel

private theorem box30328_14_gram360_run : box30328_14_gram359_left.bind (run row30328Orientation.signs 3 0x517071507120) = box30328_14_gram360_run0 :=
  box30328_14_gram360_run0_eq

def box30328_14_gram360 : Tree 12 := .close 3 0x517071507120
private theorem box30328_14_gram360_checked : box30328_14_gram360.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram359_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram360_run (by decide +kernel)

private def box30328_14_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram359_right.bind (run row30328Orientation.signs 27 0x7632725171507130321063b831b7b3a5b1a571a5a175a372a17272a086507120531053a7a07380736572a3723172a072607232707230))).map Grid.toRows)
private def box30328_14_gram361_run0 : Option (Grid 12) := box30328_14_gram361_run0Rows.map Grid.ofRows
private theorem box30328_14_gram361_run0_eq : (box30328_14_gram359_right.bind (run row30328Orientation.signs 27 0x7632725171507130321063b831b7b3a5b1a571a5a175a372a17272a086507120531053a7a07380736572a3723172a072607232707230)) = box30328_14_gram361_run0 := by decide +kernel

private theorem box30328_14_gram361_run : box30328_14_gram359_right.bind (run row30328Orientation.signs 27 0x7632725171507130321063b831b7b3a5b1a571a5a175a372a17272a086507120531053a7a07380736572a3723172a072607232707230) = box30328_14_gram361_run0 :=
  box30328_14_gram361_run0_eq

def box30328_14_gram361 : Tree 12 := .close 27 0x7632725171507130321063b831b7b3a5b1a571a5a175a372a17272a086507120531053a7a07380736572a3723172a072607232707230
private theorem box30328_14_gram361_checked : box30328_14_gram361.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram359_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram361_run (by decide +kernel)

def box30328_14_gram359 : Tree 12 := .split 9 0x71a572a0a1b7a0b7b05271203120b2102150 0 7 (125440880142127) box30328_14_gram360 box30328_14_gram361
private theorem box30328_14_gram359_checked : box30328_14_gram359.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram357_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram359_run box30328_14_gram359_left_eq box30328_14_gram359_right_eq box30328_14_gram360_checked box30328_14_gram361_checked

def box30328_14_gram357 : Tree 12 := .split 22 0x327072a0a07272a0a07272a0a07272a0a07272a0a07272a0b21065b7a1b765a7b3a7b0a787b5ba75a0727120 0 5 (125440880142127) box30328_14_gram358 box30328_14_gram359
private theorem box30328_14_gram357_checked : box30328_14_gram357.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram349_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram357_run box30328_14_gram357_left_eq box30328_14_gram357_right_eq box30328_14_gram358_checked box30328_14_gram359_checked

def box30328_14_gram349 : Tree 12 := .split 0 0x0 5 7 (-141073294250229) box30328_14_gram350 box30328_14_gram357
private theorem box30328_14_gram349_checked : box30328_14_gram349.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram348_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram349_run box30328_14_gram349_left_eq box30328_14_gram349_right_eq box30328_14_gram350_checked box30328_14_gram357_checked

private def box30328_14_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram348_right.bind (run row30328Orientation.signs 18 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07380736372327072507230))).map Grid.toRows)
private def box30328_14_gram362_run0 : Option (Grid 12) := box30328_14_gram362_run0Rows.map Grid.ofRows
private theorem box30328_14_gram362_run0_eq : (box30328_14_gram348_right.bind (run row30328Orientation.signs 18 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07380736372327072507230)) = box30328_14_gram362_run0 := by decide +kernel

private theorem box30328_14_gram362_run : box30328_14_gram348_right.bind (run row30328Orientation.signs 18 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07380736372327072507230) = box30328_14_gram362_run0 :=
  box30328_14_gram362_run0_eq

private def box30328_14_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram362_run0 0 0 5 7 (-141073294250229) false).map Grid.toRows)
private def box30328_14_gram362_left : Option (Grid 12) := box30328_14_gram362_leftRows.map Grid.ofRows
private theorem box30328_14_gram362_left_eq : splitChild? row30328Orientation.signs box30328_14_gram362_run0 0 0 5 7 (-141073294250229) false = box30328_14_gram362_left := by decide +kernel

private def box30328_14_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram362_run0 0 0 5 7 (-141073294250229) true).map Grid.toRows)
private def box30328_14_gram362_right : Option (Grid 12) := box30328_14_gram362_rightRows.map Grid.ofRows
private theorem box30328_14_gram362_right_eq : splitChild? row30328Orientation.signs box30328_14_gram362_run0 0 0 5 7 (-141073294250229) true = box30328_14_gram362_right := by decide +kernel

private def box30328_14_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram362_left.bind (run row30328Orientation.signs 32 0x80b6b08380736073b05280526052b3a082508230b21063b882b680b68765b073607386536572a372a072b052b3a072a0637065205320b21063b853b7b0736073b052b3a0b2a063b8b073a372b0526052b3a0b2a032708650b073b3a26572a372a072b052605272a063703270b2a7b2a5ba756572a072607272a0))).map Grid.toRows)
private def box30328_14_gram363_run0 : Option (Grid 12) := box30328_14_gram363_run0Rows.map Grid.ofRows
private theorem box30328_14_gram363_run0_eq : (box30328_14_gram362_left.bind (run row30328Orientation.signs 32 0x80b6b08380736073b05280526052b3a082508230b21063b882b680b68765b073607386536572a372a072b052b3a072a0637065205320b21063b853b7b0736073b052b3a0b2a063b8b073a372b0526052b3a0b2a032708650b073b3a26572a372a072b052605272a063703270b2a7b2a5ba756572a072607272a0)) = box30328_14_gram363_run0 := by decide +kernel

private def box30328_14_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram363_run0.bind (run row30328Orientation.signs 29 0x80b6b08380736073b05280526052b3a082508230b21063b882b680b68765b073607386536572a372a072b052b3a072a0637065205320b21063b8))).map Grid.toRows)
private def box30328_14_gram363_run32 : Option (Grid 12) := box30328_14_gram363_run32Rows.map Grid.ofRows
private theorem box30328_14_gram363_run32_eq : (box30328_14_gram363_run0.bind (run row30328Orientation.signs 29 0x80b6b08380736073b05280526052b3a082508230b21063b882b680b68765b073607386536572a372a072b052b3a072a0637065205320b21063b8)) = box30328_14_gram363_run32 := by decide +kernel

private theorem box30328_14_gram363_run : box30328_14_gram362_left.bind (run row30328Orientation.signs 61 0x80b6b08380736073b05280526052b3a082508230b21063b882b680b68765b073607386536572a372a072b052b3a072a0637065205320b21063b853b7b0736073b052b3a0b2a063b8b073a372b0526052b3a0b2a032708650b073b3a26572a372a072b052605272a063703270b2a7b2a5ba756572a072607272a0) = box30328_14_gram363_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x80b6b08380736073b05280526052b3a082508230b21063b882b680b68765b073607386536572a372a072b052b3a072a0637065205320b21063b853b7b0736073b052b3a0b2a063b8b073a372b0526052b3a0b2a032708650b073b3a26572a372a072b052605272a063703270b2a7b2a5ba756572a072607272a0 box30328_14_gram363_run0_eq (box30328_14_gram363_run32_eq)

def box30328_14_gram363 : Tree 12 := .close 61 0x80b6b08380736073b05280526052b3a082508230b21063b882b680b68765b073607386536572a372a072b052b3a072a0637065205320b21063b853b7b0736073b052b3a0b2a063b8b073a372b0526052b3a0b2a032708650b073b3a26572a372a072b052605272a063703270b2a7b2a5ba756572a072607272a0
private theorem box30328_14_gram363_checked : box30328_14_gram363.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram362_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram363_run (by decide +kernel)

private def box30328_14_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram362_right.bind (run row30328Orientation.signs 32 0x87658763637287323270726087307620652063b882b660738653805263706520b21063b882b6b3a5b07360736370865082508230532063b8b2a7b2a6b3a58073a672a372607272a032708650532065a7b3a753a787b5ba756572a372a072607272a03270))).map Grid.toRows)
private def box30328_14_gram364_run0 : Option (Grid 12) := box30328_14_gram364_run0Rows.map Grid.ofRows
private theorem box30328_14_gram364_run0_eq : (box30328_14_gram362_right.bind (run row30328Orientation.signs 32 0x87658763637287323270726087307620652063b882b660738653805263706520b21063b882b6b3a5b07360736370865082508230532063b8b2a7b2a6b3a58073a672a372607272a032708650532065a7b3a753a787b5ba756572a372a072607272a03270)) = box30328_14_gram364_run0 := by decide +kernel

private def box30328_14_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram364_run0.bind (run row30328Orientation.signs 18 0x87658763637287323270726087307620652063b882b660738653805263706520b21063b8))).map Grid.toRows)
private def box30328_14_gram364_run32 : Option (Grid 12) := box30328_14_gram364_run32Rows.map Grid.ofRows
private theorem box30328_14_gram364_run32_eq : (box30328_14_gram364_run0.bind (run row30328Orientation.signs 18 0x87658763637287323270726087307620652063b882b660738653805263706520b21063b8)) = box30328_14_gram364_run32 := by decide +kernel

private theorem box30328_14_gram364_run : box30328_14_gram362_right.bind (run row30328Orientation.signs 50 0x87658763637287323270726087307620652063b882b660738653805263706520b21063b882b6b3a5b07360736370865082508230532063b8b2a7b2a6b3a58073a672a372607272a032708650532065a7b3a753a787b5ba756572a372a072607272a03270) = box30328_14_gram364_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x87658763637287323270726087307620652063b882b660738653805263706520b21063b882b6b3a5b07360736370865082508230532063b8b2a7b2a6b3a58073a672a372607272a032708650532065a7b3a753a787b5ba756572a372a072607272a03270 box30328_14_gram364_run0_eq (box30328_14_gram364_run32_eq)

def box30328_14_gram364 : Tree 12 := .close 50 0x87658763637287323270726087307620652063b882b660738653805263706520b21063b882b6b3a5b07360736370865082508230532063b8b2a7b2a6b3a58073a672a372607272a032708650532065a7b3a753a787b5ba756572a372a072607272a03270
private theorem box30328_14_gram364_checked : box30328_14_gram364.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram362_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram364_run (by decide +kernel)

def box30328_14_gram362 : Tree 12 := .split 18 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07380736372327072507230 5 7 (-141073294250229) box30328_14_gram363 box30328_14_gram364
private theorem box30328_14_gram362_checked : box30328_14_gram362.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram348_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram362_run box30328_14_gram362_left_eq box30328_14_gram362_right_eq box30328_14_gram363_checked box30328_14_gram364_checked

def box30328_14_gram348 : Tree 12 := .split 1 0x2150 0 7 (137029133327610) box30328_14_gram349 box30328_14_gram362
theorem box30328_14_gram348_checked : box30328_14_gram348.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram347_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram348_run box30328_14_gram348_left_eq box30328_14_gram348_right_eq box30328_14_gram349_checked box30328_14_gram362_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
