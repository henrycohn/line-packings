module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram304_left.bind (run row30328Orientation.signs 19 0x71b0b3a0a370a072b071a05172b56372a172b052b271721072b571a5a172b27171b032707210))).map Grid.toRows)
private def box30328_30_gram305_run0 : Option (Grid 12) := box30328_30_gram305_run0Rows.map Grid.ofRows
private theorem box30328_30_gram305_run0_eq : (box30328_30_gram304_left.bind (run row30328Orientation.signs 19 0x71b0b3a0a370a072b071a05172b56372a172b052b271721072b571a5a172b27171b032707210)) = box30328_30_gram305_run0 := by decide +kernel

private theorem box30328_30_gram305_run : box30328_30_gram304_left.bind (run row30328Orientation.signs 19 0x71b0b3a0a370a072b071a05172b56372a172b052b271721072b571a5a172b27171b032707210) = box30328_30_gram305_run0 :=
  box30328_30_gram305_run0_eq

private def box30328_30_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram305_run0 0 0 5 7 (-199598293162056) false).map Grid.toRows)
private def box30328_30_gram305_left : Option (Grid 12) := box30328_30_gram305_leftRows.map Grid.ofRows
private theorem box30328_30_gram305_left_eq : splitChild? row30328Orientation.signs box30328_30_gram305_run0 0 0 5 7 (-199598293162056) false = box30328_30_gram305_left := by decide +kernel

private def box30328_30_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram305_run0 0 0 5 7 (-199598293162056) true).map Grid.toRows)
private def box30328_30_gram305_right : Option (Grid 12) := box30328_30_gram305_rightRows.map Grid.ofRows
private theorem box30328_30_gram305_right_eq : splitChild? row30328Orientation.signs box30328_30_gram305_run0 0 0 5 7 (-199598293162056) true = box30328_30_gram305_right := by decide +kernel

private def box30328_30_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram305_left.bind (run row30328Orientation.signs 8 0xb3a0a370a072b071a8b572b571a5ba75))).map Grid.toRows)
private def box30328_30_gram306_run0 : Option (Grid 12) := box30328_30_gram306_run0Rows.map Grid.ofRows
private theorem box30328_30_gram306_run0_eq : (box30328_30_gram305_left.bind (run row30328Orientation.signs 8 0xb3a0a370a072b071a8b572b571a5ba75)) = box30328_30_gram306_run0 := by decide +kernel

private theorem box30328_30_gram306_run : box30328_30_gram305_left.bind (run row30328Orientation.signs 8 0xb3a0a370a072b071a8b572b571a5ba75) = box30328_30_gram306_run0 :=
  box30328_30_gram306_run0_eq

private def box30328_30_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram306_run0 0 0 0 5 (125308936066736) false).map Grid.toRows)
private def box30328_30_gram306_left : Option (Grid 12) := box30328_30_gram306_leftRows.map Grid.ofRows
private theorem box30328_30_gram306_left_eq : splitChild? row30328Orientation.signs box30328_30_gram306_run0 0 0 0 5 (125308936066736) false = box30328_30_gram306_left := by decide +kernel

private def box30328_30_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram306_run0 0 0 0 5 (125308936066736) true).map Grid.toRows)
private def box30328_30_gram306_right : Option (Grid 12) := box30328_30_gram306_rightRows.map Grid.ofRows
private theorem box30328_30_gram306_right_eq : splitChild? row30328Orientation.signs box30328_30_gram306_run0 0 0 0 5 (125308936066736) true = box30328_30_gram306_right := by decide +kernel

private def box30328_30_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram306_left.bind (run row30328Orientation.signs 32 0x43b882b674838672873282b686728732b41082b686538253653263b882b686536372321086ba53b7a853a3724031a6b065b0b3703170321043b853b731b7a672657261726072b071b37071203120b4107210b052a051b2502150))).map Grid.toRows)
private def box30328_30_gram307_run0 : Option (Grid 12) := box30328_30_gram307_run0Rows.map Grid.ofRows
private theorem box30328_30_gram307_run0_eq : (box30328_30_gram306_left.bind (run row30328Orientation.signs 32 0x43b882b674838672873282b686728732b41082b686538253653263b882b686536372321086ba53b7a853a3724031a6b065b0b3703170321043b853b731b7a672657261726072b071b37071203120b4107210b052a051b2502150)) = box30328_30_gram307_run0 := by decide +kernel

private def box30328_30_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram307_run0.bind (run row30328Orientation.signs 13 0x43b882b674838672873282b686728732b41082b6865382536532))).map Grid.toRows)
private def box30328_30_gram307_run32 : Option (Grid 12) := box30328_30_gram307_run32Rows.map Grid.ofRows
private theorem box30328_30_gram307_run32_eq : (box30328_30_gram307_run0.bind (run row30328Orientation.signs 13 0x43b882b674838672873282b686728732b41082b6865382536532)) = box30328_30_gram307_run32 := by decide +kernel

private theorem box30328_30_gram307_run : box30328_30_gram306_left.bind (run row30328Orientation.signs 45 0x43b882b674838672873282b686728732b41082b686538253653263b882b686536372321086ba53b7a853a3724031a6b065b0b3703170321043b853b731b7a672657261726072b071b37071203120b4107210b052a051b2502150) = box30328_30_gram307_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x43b882b674838672873282b686728732b41082b686538253653263b882b686536372321086ba53b7a853a3724031a6b065b0b3703170321043b853b731b7a672657261726072b071b37071203120b4107210b052a051b2502150 box30328_30_gram307_run0_eq (box30328_30_gram307_run32_eq)

private def box30328_30_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram307_run32 0 0 0 7 (80399494131143) false).map Grid.toRows)
private def box30328_30_gram307_left : Option (Grid 12) := box30328_30_gram307_leftRows.map Grid.ofRows
private theorem box30328_30_gram307_left_eq : splitChild? row30328Orientation.signs box30328_30_gram307_run32 0 0 0 7 (80399494131143) false = box30328_30_gram307_left := by decide +kernel

private def box30328_30_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram307_run32 0 0 0 7 (80399494131143) true).map Grid.toRows)
private def box30328_30_gram307_right : Option (Grid 12) := box30328_30_gram307_rightRows.map Grid.ofRows
private theorem box30328_30_gram307_right_eq : splitChild? row30328Orientation.signs box30328_30_gram307_run32 0 0 0 7 (80399494131143) true = box30328_30_gram307_right := by decide +kernel

private def box30328_30_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram307_left.bind (run row30328Orientation.signs 25 0x64b1b471b461746164317460b15064a963b8a4324271a6b0a25074834382a3726172a07260724271b0714231317071207210))).map Grid.toRows)
private def box30328_30_gram308_run0 : Option (Grid 12) := box30328_30_gram308_run0Rows.map Grid.ofRows
private theorem box30328_30_gram308_run0_eq : (box30328_30_gram307_left.bind (run row30328Orientation.signs 25 0x64b1b471b461746164317460b15064a963b8a4324271a6b0a25074834382a3726172a07260724271b0714231317071207210)) = box30328_30_gram308_run0 := by decide +kernel

private theorem box30328_30_gram308_run : box30328_30_gram307_left.bind (run row30328Orientation.signs 25 0x64b1b471b461746164317460b15064a963b8a4324271a6b0a25074834382a3726172a07260724271b0714231317071207210) = box30328_30_gram308_run0 :=
  box30328_30_gram308_run0_eq

def box30328_30_gram308 : Tree 12 := .close 25 0x64b1b471b461746164317460b15064a963b8a4324271a6b0a25074834382a3726172a07260724271b0714231317071207210
private theorem box30328_30_gram308_checked : box30328_30_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram307_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram308_run (by decide +kernel)

private def box30328_30_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram307_right.bind (run row30328Orientation.signs 32 0x64324361634164a942a34263a43242714361643164a963b84382a4327432427182b674838653a2534382a37263728732653242715310321063b853b782b67483867287324231b3703170))).map Grid.toRows)
private def box30328_30_gram309_run0 : Option (Grid 12) := box30328_30_gram309_run0Rows.map Grid.ofRows
private theorem box30328_30_gram309_run0_eq : (box30328_30_gram307_right.bind (run row30328Orientation.signs 32 0x64324361634164a942a34263a43242714361643164a963b84382a4327432427182b674838653a2534382a37263728732653242715310321063b853b782b67483867287324231b3703170)) = box30328_30_gram309_run0 := by decide +kernel

private def box30328_30_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram309_run0.bind (run row30328Orientation.signs 5 0x64324361634164a942a3))).map Grid.toRows)
private def box30328_30_gram309_run32 : Option (Grid 12) := box30328_30_gram309_run32Rows.map Grid.ofRows
private theorem box30328_30_gram309_run32_eq : (box30328_30_gram309_run0.bind (run row30328Orientation.signs 5 0x64324361634164a942a3)) = box30328_30_gram309_run32 := by decide +kernel

private theorem box30328_30_gram309_run : box30328_30_gram307_right.bind (run row30328Orientation.signs 37 0x64324361634164a942a34263a43242714361643164a963b84382a4327432427182b674838653a2534382a37263728732653242715310321063b853b782b67483867287324231b3703170) = box30328_30_gram309_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x64324361634164a942a34263a43242714361643164a963b84382a4327432427182b674838653a2534382a37263728732653242715310321063b853b782b67483867287324231b3703170 box30328_30_gram309_run0_eq (box30328_30_gram309_run32_eq)

def box30328_30_gram309 : Tree 12 := .close 37 0x64324361634164a942a34263a43242714361643164a963b84382a4327432427182b674838653a2534382a37263728732653242715310321063b853b782b67483867287324231b3703170
private theorem box30328_30_gram309_checked : box30328_30_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram307_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram309_run (by decide +kernel)

def box30328_30_gram307 : Tree 12 := .split 45 0x43b882b674838672873282b686728732b41082b686538253653263b882b686536372321086ba53b7a853a3724031a6b065b0b3703170321043b853b731b7a672657261726072b071b37071203120b4107210b052a051b2502150 0 7 (80399494131143) box30328_30_gram308 box30328_30_gram309
private theorem box30328_30_gram307_checked : box30328_30_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram306_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram307_run box30328_30_gram307_left_eq box30328_30_gram307_right_eq box30328_30_gram308_checked box30328_30_gram309_checked

private def box30328_30_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram306_right.bind (run row30328Orientation.signs 20 0x86baa8536052a6b065b043b853b731b7a672607271b072a0b370a370b410a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_30_gram310_run0 : Option (Grid 12) := box30328_30_gram310_run0Rows.map Grid.ofRows
private theorem box30328_30_gram310_run0_eq : (box30328_30_gram306_right.bind (run row30328Orientation.signs 20 0x86baa8536052a6b065b043b853b731b7a672607271b072a0b370a370b410a0b5b0a5b052a0512150)) = box30328_30_gram310_run0 := by decide +kernel

private theorem box30328_30_gram310_run : box30328_30_gram306_right.bind (run row30328Orientation.signs 20 0x86baa8536052a6b065b043b853b731b7a672607271b072a0b370a370b410a0b5b0a5b052a0512150) = box30328_30_gram310_run0 :=
  box30328_30_gram310_run0_eq

private def box30328_30_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram310_run0 0 0 0 7 (80399494131143) false).map Grid.toRows)
private def box30328_30_gram310_left : Option (Grid 12) := box30328_30_gram310_leftRows.map Grid.ofRows
private theorem box30328_30_gram310_left_eq : splitChild? row30328Orientation.signs box30328_30_gram310_run0 0 0 0 7 (80399494131143) false = box30328_30_gram310_left := by decide +kernel

private def box30328_30_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram310_run0 0 0 0 7 (80399494131143) true).map Grid.toRows)
private def box30328_30_gram310_right : Option (Grid 12) := box30328_30_gram310_rightRows.map Grid.ofRows
private theorem box30328_30_gram310_right_eq : splitChild? row30328Orientation.signs box30328_30_gram310_run0 0 0 0 7 (80399494131143) true = box30328_30_gram310_right := by decide +kernel

private def box30328_30_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram310_left.bind (run row30328Orientation.signs 32 0x42a34263a253a3724361643164a963b8a253a48243828672a8328732a43242714231a6b0315043b853b782b6a8538653a2538253a372637265b0b370b41074105310321063b882b686536172a0726072b271b0716370317071207210))).map Grid.toRows)
private def box30328_30_gram311_run0 : Option (Grid 12) := box30328_30_gram311_run0Rows.map Grid.ofRows
private theorem box30328_30_gram311_run0_eq : (box30328_30_gram310_left.bind (run row30328Orientation.signs 32 0x42a34263a253a3724361643164a963b8a253a48243828672a8328732a43242714231a6b0315043b853b782b6a8538653a2538253a372637265b0b370b41074105310321063b882b686536172a0726072b271b0716370317071207210)) = box30328_30_gram311_run0 := by decide +kernel

private def box30328_30_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram311_run0.bind (run row30328Orientation.signs 14 0x42a34263a253a3724361643164a963b8a253a48243828672a8328732))).map Grid.toRows)
private def box30328_30_gram311_run32 : Option (Grid 12) := box30328_30_gram311_run32Rows.map Grid.ofRows
private theorem box30328_30_gram311_run32_eq : (box30328_30_gram311_run0.bind (run row30328Orientation.signs 14 0x42a34263a253a3724361643164a963b8a253a48243828672a8328732)) = box30328_30_gram311_run32 := by decide +kernel

private theorem box30328_30_gram311_run : box30328_30_gram310_left.bind (run row30328Orientation.signs 46 0x42a34263a253a3724361643164a963b8a253a48243828672a8328732a43242714231a6b0315043b853b782b6a8538653a2538253a372637265b0b370b41074105310321063b882b686536172a0726072b271b0716370317071207210) = box30328_30_gram311_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x42a34263a253a3724361643164a963b8a253a48243828672a8328732a43242714231a6b0315043b853b782b6a8538653a2538253a372637265b0b370b41074105310321063b882b686536172a0726072b271b0716370317071207210 box30328_30_gram311_run0_eq (box30328_30_gram311_run32_eq)

def box30328_30_gram311 : Tree 12 := .close 46 0x42a34263a253a3724361643164a963b8a253a48243828672a8328732a43242714231a6b0315043b853b782b6a8538653a2538253a372637265b0b370b41074105310321063b882b686536172a0726072b271b0716370317071207210
private theorem box30328_30_gram311_checked : box30328_30_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram310_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram311_run (by decide +kernel)

private def box30328_30_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram310_right.bind (run row30328Orientation.signs 32 0x72a442a34263a432643242717461436172a0748064a963b88073865387326532a432743242716431403187b0a6b0748063b87483a2534382a372637261726072805282b68653873265324271403172a063b843b882b67483807387538653a2538253a372637287326532423131508230b4105310321063b853b782b687b38073875386534031b370637053703170))).map Grid.toRows)
private def box30328_30_gram312_run0 : Option (Grid 12) := box30328_30_gram312_run0Rows.map Grid.ofRows
private theorem box30328_30_gram312_run0_eq : (box30328_30_gram310_right.bind (run row30328Orientation.signs 32 0x72a442a34263a432643242717461436172a0748064a963b88073865387326532a432743242716431403187b0a6b0748063b87483a2534382a372637261726072805282b68653873265324271403172a063b843b882b67483807387538653a2538253a372637287326532423131508230b4105310321063b853b782b687b38073875386534031b370637053703170)) = box30328_30_gram312_run0 := by decide +kernel

private def box30328_30_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram312_run0.bind (run row30328Orientation.signs 32 0x72a442a34263a432643242717461436172a0748064a963b88073865387326532a432743242716431403187b0a6b0748063b87483a2534382a372637261726072805282b686538732653242714031))).map Grid.toRows)
private def box30328_30_gram312_run32 : Option (Grid 12) := box30328_30_gram312_run32Rows.map Grid.ofRows
private theorem box30328_30_gram312_run32_eq : (box30328_30_gram312_run0.bind (run row30328Orientation.signs 32 0x72a442a34263a432643242717461436172a0748064a963b88073865387326532a432743242716431403187b0a6b0748063b87483a2534382a372637261726072805282b686538732653242714031)) = box30328_30_gram312_run32 := by decide +kernel

private def box30328_30_gram312_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram312_run32.bind (run row30328Orientation.signs 7 0x72a442a34263a432643242717461))).map Grid.toRows)
private def box30328_30_gram312_run64 : Option (Grid 12) := box30328_30_gram312_run64Rows.map Grid.ofRows
private theorem box30328_30_gram312_run64_eq : (box30328_30_gram312_run32.bind (run row30328Orientation.signs 7 0x72a442a34263a432643242717461)) = box30328_30_gram312_run64 := by decide +kernel

private theorem box30328_30_gram312_run : box30328_30_gram310_right.bind (run row30328Orientation.signs 71 0x72a442a34263a432643242717461436172a0748064a963b88073865387326532a432743242716431403187b0a6b0748063b87483a2534382a372637261726072805282b68653873265324271403172a063b843b882b67483807387538653a2538253a372637287326532423131508230b4105310321063b853b782b687b38073875386534031b370637053703170) = box30328_30_gram312_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x72a442a34263a432643242717461436172a0748064a963b88073865387326532a432743242716431403187b0a6b0748063b87483a2534382a372637261726072805282b68653873265324271403172a063b843b882b67483807387538653a2538253a372637287326532423131508230b4105310321063b853b782b687b38073875386534031b370637053703170 box30328_30_gram312_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x72a442a34263a432643242717461436172a0748064a963b88073865387326532a432743242716431403187b0a6b0748063b87483a2534382a372637261726072805282b686538732653242714031 box30328_30_gram312_run32_eq (box30328_30_gram312_run64_eq))

def box30328_30_gram312 : Tree 12 := .close 71 0x72a442a34263a432643242717461436172a0748064a963b88073865387326532a432743242716431403187b0a6b0748063b87483a2534382a372637261726072805282b68653873265324271403172a063b843b882b67483807387538653a2538253a372637287326532423131508230b4105310321063b853b782b687b38073875386534031b370637053703170
private theorem box30328_30_gram312_checked : box30328_30_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram310_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram312_run (by decide +kernel)

def box30328_30_gram310 : Tree 12 := .split 20 0x86baa8536052a6b065b043b853b731b7a672607271b072a0b370a370b410a0b5b0a5b052a0512150 0 7 (80399494131143) box30328_30_gram311 box30328_30_gram312
private theorem box30328_30_gram310_checked : box30328_30_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram306_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram310_run box30328_30_gram310_left_eq box30328_30_gram310_right_eq box30328_30_gram311_checked box30328_30_gram312_checked

def box30328_30_gram306 : Tree 12 := .split 8 0xb3a0a370a072b071a8b572b571a5ba75 0 5 (125308936066736) box30328_30_gram307 box30328_30_gram310
private theorem box30328_30_gram306_checked : box30328_30_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram305_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram306_run box30328_30_gram306_left_eq box30328_30_gram306_right_eq box30328_30_gram307_checked box30328_30_gram310_checked

private def box30328_30_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram305_right.bind (run row30328Orientation.signs 32 0x42a34263a25343a25382a37242717461436164317480315064a963b882768073a2538253a4825382438286728052a8328732a4324271827687657483a853a253825353828672a3728732653263b882768653a2538253a372873242314031873063b843b853b782b680b68653637286b1a6b065b0b3705320b410321053b76172a072607274b1b071b3a0a3703170b2507120721031b7a0b7b0a7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_30_gram313_run0 : Option (Grid 12) := box30328_30_gram313_run0Rows.map Grid.ofRows
private theorem box30328_30_gram313_run0_eq : (box30328_30_gram305_right.bind (run row30328Orientation.signs 32 0x42a34263a25343a25382a37242717461436164317480315064a963b882768073a2538253a4825382438286728052a8328732a4324271827687657483a853a253825353828672a3728732653263b882768653a2538253a372873242314031873063b843b853b782b680b68653637286b1a6b065b0b3705320b410321053b76172a072607274b1b071b3a0a3703170b2507120721031b7a0b7b0a7a8b572b571a5ba75)) = box30328_30_gram313_run0 := by decide +kernel

private def box30328_30_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram313_run0.bind (run row30328Orientation.signs 32 0x42a34263a25343a25382a37242717461436164317480315064a963b882768073a2538253a4825382438286728052a8328732a4324271827687657483a853a253825353828672a3728732653263b882768653a2538253a372873242314031873063b8))).map Grid.toRows)
private def box30328_30_gram313_run32 : Option (Grid 12) := box30328_30_gram313_run32Rows.map Grid.ofRows
private theorem box30328_30_gram313_run32_eq : (box30328_30_gram313_run0.bind (run row30328Orientation.signs 32 0x42a34263a25343a25382a37242717461436164317480315064a963b882768073a2538253a4825382438286728052a8328732a4324271827687657483a853a253825353828672a3728732653263b882768653a2538253a372873242314031873063b8)) = box30328_30_gram313_run32 := by decide +kernel

private def box30328_30_gram313_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram313_run32.bind (run row30328Orientation.signs 17 0x42a34263a25343a25382a37242717461436164317480315064a963b882768073a253))).map Grid.toRows)
private def box30328_30_gram313_run64 : Option (Grid 12) := box30328_30_gram313_run64Rows.map Grid.ofRows
private theorem box30328_30_gram313_run64_eq : (box30328_30_gram313_run32.bind (run row30328Orientation.signs 17 0x42a34263a25343a25382a37242717461436164317480315064a963b882768073a253)) = box30328_30_gram313_run64 := by decide +kernel

private theorem box30328_30_gram313_run : box30328_30_gram305_right.bind (run row30328Orientation.signs 81 0x42a34263a25343a25382a37242717461436164317480315064a963b882768073a2538253a4825382438286728052a8328732a4324271827687657483a853a253825353828672a3728732653263b882768653a2538253a372873242314031873063b843b853b782b680b68653637286b1a6b065b0b3705320b410321053b76172a072607274b1b071b3a0a3703170b2507120721031b7a0b7b0a7a8b572b571a5ba75) = box30328_30_gram313_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x42a34263a25343a25382a37242717461436164317480315064a963b882768073a2538253a4825382438286728052a8328732a4324271827687657483a853a253825353828672a3728732653263b882768653a2538253a372873242314031873063b843b853b782b680b68653637286b1a6b065b0b3705320b410321053b76172a072607274b1b071b3a0a3703170b2507120721031b7a0b7b0a7a8b572b571a5ba75 box30328_30_gram313_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x42a34263a25343a25382a37242717461436164317480315064a963b882768073a2538253a4825382438286728052a8328732a4324271827687657483a853a253825353828672a3728732653263b882768653a2538253a372873242314031873063b8 box30328_30_gram313_run32_eq (box30328_30_gram313_run64_eq))

def box30328_30_gram313 : Tree 12 := .close 81 0x42a34263a25343a25382a37242717461436164317480315064a963b882768073a2538253a4825382438286728052a8328732a4324271827687657483a853a253825353828672a3728732653263b882768653a2538253a372873242314031873063b843b853b782b680b68653637286b1a6b065b0b3705320b410321053b76172a072607274b1b071b3a0a3703170b2507120721031b7a0b7b0a7a8b572b571a5ba75
private theorem box30328_30_gram313_checked : box30328_30_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram305_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram313_run (by decide +kernel)

def box30328_30_gram305 : Tree 12 := .split 19 0x71b0b3a0a370a072b071a05172b56372a172b052b271721072b571a5a172b27171b032707210 5 7 (-199598293162056) box30328_30_gram306 box30328_30_gram313
theorem box30328_30_gram305_checked : box30328_30_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram304_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram305_run box30328_30_gram305_left_eq box30328_30_gram305_right_eq box30328_30_gram306_checked box30328_30_gram313_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
