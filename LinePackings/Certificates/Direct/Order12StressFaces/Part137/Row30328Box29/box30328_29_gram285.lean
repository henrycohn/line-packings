module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram284_left.bind (run row30328Orientation.signs 19 0xa370a072b3a072a0a3706372a072b052b271b071a051a120712072b5a072b271327071207210))).map Grid.toRows)
private def box30328_29_gram285_run0 : Option (Grid 12) := box30328_29_gram285_run0Rows.map Grid.ofRows
private theorem box30328_29_gram285_run0_eq : (box30328_29_gram284_left.bind (run row30328Orientation.signs 19 0xa370a072b3a072a0a3706372a072b052b271b071a051a120712072b5a072b271327071207210)) = box30328_29_gram285_run0 := by decide +kernel

private theorem box30328_29_gram285_run : box30328_29_gram284_left.bind (run row30328Orientation.signs 19 0xa370a072b3a072a0a3706372a072b052b271b071a051a120712072b5a072b271327071207210) = box30328_29_gram285_run0 :=
  box30328_29_gram285_run0_eq

private def box30328_29_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram285_run0 0 0 5 7 (-199344004237883) false).map Grid.toRows)
private def box30328_29_gram285_left : Option (Grid 12) := box30328_29_gram285_leftRows.map Grid.ofRows
private theorem box30328_29_gram285_left_eq : splitChild? row30328Orientation.signs box30328_29_gram285_run0 0 0 5 7 (-199344004237883) false = box30328_29_gram285_left := by decide +kernel

private def box30328_29_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram285_run0 0 0 5 7 (-199344004237883) true).map Grid.toRows)
private def box30328_29_gram285_right : Option (Grid 12) := box30328_29_gram285_rightRows.map Grid.ofRows
private theorem box30328_29_gram285_right_eq : splitChild? row30328Orientation.signs box30328_29_gram285_run0 0 0 5 7 (-199344004237883) true = box30328_29_gram285_right := by decide +kernel

private def box30328_29_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram285_left.bind (run row30328Orientation.signs 10 0x53b7b370b07171b0b071b3a0a8b572b571a5ba75))).map Grid.toRows)
private def box30328_29_gram286_run0 : Option (Grid 12) := box30328_29_gram286_run0Rows.map Grid.ofRows
private theorem box30328_29_gram286_run0_eq : (box30328_29_gram285_left.bind (run row30328Orientation.signs 10 0x53b7b370b07171b0b071b3a0a8b572b571a5ba75)) = box30328_29_gram286_run0 := by decide +kernel

private theorem box30328_29_gram286_run : box30328_29_gram285_left.bind (run row30328Orientation.signs 10 0x53b7b370b07171b0b071b3a0a8b572b571a5ba75) = box30328_29_gram286_run0 :=
  box30328_29_gram286_run0_eq

private def box30328_29_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram286_run0 0 0 0 5 (124953344986881) false).map Grid.toRows)
private def box30328_29_gram286_left : Option (Grid 12) := box30328_29_gram286_leftRows.map Grid.ofRows
private theorem box30328_29_gram286_left_eq : splitChild? row30328Orientation.signs box30328_29_gram286_run0 0 0 0 5 (124953344986881) false = box30328_29_gram286_left := by decide +kernel

private def box30328_29_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram286_run0 0 0 0 5 (124953344986881) true).map Grid.toRows)
private def box30328_29_gram286_right : Option (Grid 12) := box30328_29_gram286_rightRows.map Grid.ofRows
private theorem box30328_29_gram286_right_eq : splitChild? row30328Orientation.signs box30328_29_gram286_run0 0 0 0 5 (124953344986881) true = box30328_29_gram286_right := by decide +kernel

private def box30328_29_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram286_left.bind (run row30328Orientation.signs 32 0x42a3426343a2643242717461436164a963b87482a43274324271643174834382867287324271423163b843b882b6748386728732b41082b686538253653263b853b782b68653a37263724031a6b065b0b370321086ba43b8a853a672a3726172a0726072b0713170b25071203120b4107210321031b7b052a0512150))).map Grid.toRows)
private def box30328_29_gram287_run0 : Option (Grid 12) := box30328_29_gram287_run0Rows.map Grid.ofRows
private theorem box30328_29_gram287_run0_eq : (box30328_29_gram286_left.bind (run row30328Orientation.signs 32 0x42a3426343a2643242717461436164a963b87482a43274324271643174834382867287324271423163b843b882b6748386728732b41082b686538253653263b853b782b68653a37263724031a6b065b0b370321086ba43b8a853a672a3726172a0726072b0713170b25071203120b4107210321031b7b052a0512150)) = box30328_29_gram287_run0 := by decide +kernel

private def box30328_29_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram287_run0.bind (run row30328Orientation.signs 30 0x42a3426343a2643242717461436164a963b87482a43274324271643174834382867287324271423163b843b882b6748386728732b41082b686538253))).map Grid.toRows)
private def box30328_29_gram287_run32 : Option (Grid 12) := box30328_29_gram287_run32Rows.map Grid.ofRows
private theorem box30328_29_gram287_run32_eq : (box30328_29_gram287_run0.bind (run row30328Orientation.signs 30 0x42a3426343a2643242717461436164a963b87482a43274324271643174834382867287324271423163b843b882b6748386728732b41082b686538253)) = box30328_29_gram287_run32 := by decide +kernel

private theorem box30328_29_gram287_run : box30328_29_gram286_left.bind (run row30328Orientation.signs 62 0x42a3426343a2643242717461436164a963b87482a43274324271643174834382867287324271423163b843b882b6748386728732b41082b686538253653263b853b782b68653a37263724031a6b065b0b370321086ba43b8a853a672a3726172a0726072b0713170b25071203120b4107210321031b7b052a0512150) = box30328_29_gram287_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x42a3426343a2643242717461436164a963b87482a43274324271643174834382867287324271423163b843b882b6748386728732b41082b686538253653263b853b782b68653a37263724031a6b065b0b370321086ba43b8a853a672a3726172a0726072b0713170b25071203120b4107210321031b7b052a0512150 box30328_29_gram287_run0_eq (box30328_29_gram287_run32_eq)

def box30328_29_gram287 : Tree 12 := .close 62 0x42a3426343a2643242717461436164a963b87482a43274324271643174834382867287324271423163b843b882b6748386728732b41082b686538253653263b853b782b68653a37263724031a6b065b0b370321086ba43b8a853a672a3726172a0726072b0713170b25071203120b4107210321031b7b052a0512150
private theorem box30328_29_gram287_checked : box30328_29_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram286_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram287_run (by decide +kernel)

private def box30328_29_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram286_right.bind (run row30328Orientation.signs 14 0x86baa8536052a6b065b043b831b76072a370a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_29_gram288_run0 : Option (Grid 12) := box30328_29_gram288_run0Rows.map Grid.ofRows
private theorem box30328_29_gram288_run0_eq : (box30328_29_gram286_right.bind (run row30328Orientation.signs 14 0x86baa8536052a6b065b043b831b76072a370a0b5b0a5b052a0512150)) = box30328_29_gram288_run0 := by decide +kernel

private theorem box30328_29_gram288_run : box30328_29_gram286_right.bind (run row30328Orientation.signs 14 0x86baa8536052a6b065b043b831b76072a370a0b5b0a5b052a0512150) = box30328_29_gram288_run0 :=
  box30328_29_gram288_run0_eq

private def box30328_29_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram288_run0 0 0 0 7 (79952770717214) false).map Grid.toRows)
private def box30328_29_gram288_left : Option (Grid 12) := box30328_29_gram288_leftRows.map Grid.ofRows
private theorem box30328_29_gram288_left_eq : splitChild? row30328Orientation.signs box30328_29_gram288_run0 0 0 0 7 (79952770717214) false = box30328_29_gram288_left := by decide +kernel

private def box30328_29_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram288_run0 0 0 0 7 (79952770717214) true).map Grid.toRows)
private def box30328_29_gram288_right : Option (Grid 12) := box30328_29_gram288_rightRows.map Grid.ofRows
private theorem box30328_29_gram288_right_eq : splitChild? row30328Orientation.signs box30328_29_gram288_run0 0 0 0 7 (79952770717214) true = box30328_29_gram288_right := by decide +kernel

private def box30328_29_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram288_left.bind (run row30328Orientation.signs 32 0x43a2a3724362427174614361746064a963b87483a48243828672a8328732a43274b14271a6b082b67483a8538653a2538253a37263726172a0726072873265325310321063b853b782b687b38653b271b07142314031b3706370317071207210))).map Grid.toRows)
private def box30328_29_gram289_run0 : Option (Grid 12) := box30328_29_gram289_run0Rows.map Grid.ofRows
private theorem box30328_29_gram289_run0_eq : (box30328_29_gram288_left.bind (run row30328Orientation.signs 32 0x43a2a3724362427174614361746064a963b87483a48243828672a8328732a43274b14271a6b082b67483a8538653a2538253a37263726172a0726072873265325310321063b853b782b687b38653b271b07142314031b3706370317071207210)) = box30328_29_gram289_run0 := by decide +kernel

private def box30328_29_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram289_run0.bind (run row30328Orientation.signs 16 0x43a2a3724362427174614361746064a963b87483a48243828672a8328732a432))).map Grid.toRows)
private def box30328_29_gram289_run32 : Option (Grid 12) := box30328_29_gram289_run32Rows.map Grid.ofRows
private theorem box30328_29_gram289_run32_eq : (box30328_29_gram289_run0.bind (run row30328Orientation.signs 16 0x43a2a3724362427174614361746064a963b87483a48243828672a8328732a432)) = box30328_29_gram289_run32 := by decide +kernel

private theorem box30328_29_gram289_run : box30328_29_gram288_left.bind (run row30328Orientation.signs 48 0x43a2a3724362427174614361746064a963b87483a48243828672a8328732a43274b14271a6b082b67483a8538653a2538253a37263726172a0726072873265325310321063b853b782b687b38653b271b07142314031b3706370317071207210) = box30328_29_gram289_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x43a2a3724362427174614361746064a963b87483a48243828672a8328732a43274b14271a6b082b67483a8538653a2538253a37263726172a0726072873265325310321063b853b782b687b38653b271b07142314031b3706370317071207210 box30328_29_gram289_run0_eq (box30328_29_gram289_run32_eq)

def box30328_29_gram289 : Tree 12 := .close 48 0x43a2a3724362427174614361746064a963b87483a48243828672a8328732a43274b14271a6b082b67483a8538653a2538253a37263726172a0726072873265325310321063b853b782b687b38653b271b07142314031b3706370317071207210
private theorem box30328_29_gram289_checked : box30328_29_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram288_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram289_run (by decide +kernel)

private def box30328_29_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram288_right.bind (run row30328Orientation.signs 32 0x42a342634361643164a963b8a4324271748343828672a37261728732427172a043b882b674838653a2538253a372637287326532423131508230b4105310321063b853b782b687b3807387538653b370637053703170))).map Grid.toRows)
private def box30328_29_gram290_run0 : Option (Grid 12) := box30328_29_gram290_run0Rows.map Grid.ofRows
private theorem box30328_29_gram290_run0_eq : (box30328_29_gram288_right.bind (run row30328Orientation.signs 32 0x42a342634361643164a963b8a4324271748343828672a37261728732427172a043b882b674838653a2538253a372637287326532423131508230b4105310321063b853b782b687b3807387538653b370637053703170)) = box30328_29_gram290_run0 := by decide +kernel

private def box30328_29_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram290_run0.bind (run row30328Orientation.signs 11 0x42a342634361643164a963b8a4324271748343828672))).map Grid.toRows)
private def box30328_29_gram290_run32 : Option (Grid 12) := box30328_29_gram290_run32Rows.map Grid.ofRows
private theorem box30328_29_gram290_run32_eq : (box30328_29_gram290_run0.bind (run row30328Orientation.signs 11 0x42a342634361643164a963b8a4324271748343828672)) = box30328_29_gram290_run32 := by decide +kernel

private theorem box30328_29_gram290_run : box30328_29_gram288_right.bind (run row30328Orientation.signs 43 0x42a342634361643164a963b8a4324271748343828672a37261728732427172a043b882b674838653a2538253a372637287326532423131508230b4105310321063b853b782b687b3807387538653b370637053703170) = box30328_29_gram290_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x42a342634361643164a963b8a4324271748343828672a37261728732427172a043b882b674838653a2538253a372637287326532423131508230b4105310321063b853b782b687b3807387538653b370637053703170 box30328_29_gram290_run0_eq (box30328_29_gram290_run32_eq)

def box30328_29_gram290 : Tree 12 := .close 43 0x42a342634361643164a963b8a4324271748343828672a37261728732427172a043b882b674838653a2538253a372637287326532423131508230b4105310321063b853b782b687b3807387538653b370637053703170
private theorem box30328_29_gram290_checked : box30328_29_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram288_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram290_run (by decide +kernel)

def box30328_29_gram288 : Tree 12 := .split 14 0x86baa8536052a6b065b043b831b76072a370a0b5b0a5b052a0512150 0 7 (79952770717214) box30328_29_gram289 box30328_29_gram290
private theorem box30328_29_gram288_checked : box30328_29_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram286_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram288_run box30328_29_gram288_left_eq box30328_29_gram288_right_eq box30328_29_gram289_checked box30328_29_gram290_checked

def box30328_29_gram286 : Tree 12 := .split 10 0x53b7b370b07171b0b071b3a0a8b572b571a5ba75 0 5 (124953344986881) box30328_29_gram287 box30328_29_gram288
private theorem box30328_29_gram286_checked : box30328_29_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram285_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram286_run box30328_29_gram286_left_eq box30328_29_gram286_right_eq box30328_29_gram287_checked box30328_29_gram288_checked

private def box30328_29_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram285_right.bind (run row30328Orientation.signs 32 0xa64343a2a372a432643242717461436176b07480315064a963b874838073a253a482538243828672a372637261726052a832873285326532a432427164314031a6b076b063b88276876565837483a8538653a2538253605287326532423176b063b843b853b782b68653a3726372a072605286b165b0b3705320b41053103210a6726172607274b1b0713170b2507120721031b7b0a7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_29_gram291_run0 : Option (Grid 12) := box30328_29_gram291_run0Rows.map Grid.ofRows
private theorem box30328_29_gram291_run0_eq : (box30328_29_gram285_right.bind (run row30328Orientation.signs 32 0xa64343a2a372a432643242717461436176b07480315064a963b874838073a253a482538243828672a372637261726052a832873285326532a432427164314031a6b076b063b88276876565837483a8538653a2538253605287326532423176b063b843b853b782b68653a3726372a072605286b165b0b3705320b41053103210a6726172607274b1b0713170b2507120721031b7b0a7a8b572b571a5ba75)) = box30328_29_gram291_run0 := by decide +kernel

private def box30328_29_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram291_run0.bind (run row30328Orientation.signs 32 0xa64343a2a372a432643242717461436176b07480315064a963b874838073a253a482538243828672a372637261726052a832873285326532a432427164314031a6b076b063b88276876565837483a8538653a25382536052873265324231))).map Grid.toRows)
private def box30328_29_gram291_run32 : Option (Grid 12) := box30328_29_gram291_run32Rows.map Grid.ofRows
private theorem box30328_29_gram291_run32_eq : (box30328_29_gram291_run0.bind (run row30328Orientation.signs 32 0xa64343a2a372a432643242717461436176b07480315064a963b874838073a253a482538243828672a372637261726052a832873285326532a432427164314031a6b076b063b88276876565837483a8538653a25382536052873265324231)) = box30328_29_gram291_run32 := by decide +kernel

private def box30328_29_gram291_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram291_run32.bind (run row30328Orientation.signs 15 0xa64343a2a372a432643242717461436176b07480315064a963b874838073))).map Grid.toRows)
private def box30328_29_gram291_run64 : Option (Grid 12) := box30328_29_gram291_run64Rows.map Grid.ofRows
private theorem box30328_29_gram291_run64_eq : (box30328_29_gram291_run32.bind (run row30328Orientation.signs 15 0xa64343a2a372a432643242717461436176b07480315064a963b874838073)) = box30328_29_gram291_run64 := by decide +kernel

private theorem box30328_29_gram291_run : box30328_29_gram285_right.bind (run row30328Orientation.signs 79 0xa64343a2a372a432643242717461436176b07480315064a963b874838073a253a482538243828672a372637261726052a832873285326532a432427164314031a6b076b063b88276876565837483a8538653a2538253605287326532423176b063b843b853b782b68653a3726372a072605286b165b0b3705320b41053103210a6726172607274b1b0713170b2507120721031b7b0a7a8b572b571a5ba75) = box30328_29_gram291_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0xa64343a2a372a432643242717461436176b07480315064a963b874838073a253a482538243828672a372637261726052a832873285326532a432427164314031a6b076b063b88276876565837483a8538653a2538253605287326532423176b063b843b853b782b68653a3726372a072605286b165b0b3705320b41053103210a6726172607274b1b0713170b2507120721031b7b0a7a8b572b571a5ba75 box30328_29_gram291_run0_eq (run_from_eq row30328Orientation.signs 32 15 0xa64343a2a372a432643242717461436176b07480315064a963b874838073a253a482538243828672a372637261726052a832873285326532a432427164314031a6b076b063b88276876565837483a8538653a25382536052873265324231 box30328_29_gram291_run32_eq (box30328_29_gram291_run64_eq))

def box30328_29_gram291 : Tree 12 := .close 79 0xa64343a2a372a432643242717461436176b07480315064a963b874838073a253a482538243828672a372637261726052a832873285326532a432427164314031a6b076b063b88276876565837483a8538653a2538253605287326532423176b063b843b853b782b68653a3726372a072605286b165b0b3705320b41053103210a6726172607274b1b0713170b2507120721031b7b0a7a8b572b571a5ba75
private theorem box30328_29_gram291_checked : box30328_29_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram285_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram291_run (by decide +kernel)

def box30328_29_gram285 : Tree 12 := .split 19 0xa370a072b3a072a0a3706372a072b052b271b071a051a120712072b5a072b271327071207210 5 7 (-199344004237883) box30328_29_gram286 box30328_29_gram291
theorem box30328_29_gram285_checked : box30328_29_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram284_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram285_run box30328_29_gram285_left_eq box30328_29_gram285_right_eq box30328_29_gram286_checked box30328_29_gram291_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
