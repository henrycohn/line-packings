module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram261_left.bind (run row30328Orientation.signs 4 0x4210b0a5a0512150))).map Grid.toRows)
private def box30328_28_gram262_run0 : Option (Grid 12) := box30328_28_gram262_run0Rows.map Grid.ofRows
private theorem box30328_28_gram262_run0_eq : (box30328_28_gram261_left.bind (run row30328Orientation.signs 4 0x4210b0a5a0512150)) = box30328_28_gram262_run0 := by decide +kernel

private theorem box30328_28_gram262_run : box30328_28_gram261_left.bind (run row30328Orientation.signs 4 0x4210b0a5a0512150) = box30328_28_gram262_run0 :=
  box30328_28_gram262_run0_eq

private def box30328_28_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram262_run0 0 0 0 7 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram262_left : Option (Grid 12) := box30328_28_gram262_leftRows.map Grid.ofRows
private theorem box30328_28_gram262_left_eq : splitChild? row30328Orientation.signs box30328_28_gram262_run0 0 0 0 7 (85142843986937) false = box30328_28_gram262_left := by decide +kernel

private def box30328_28_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram262_run0 0 0 0 7 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram262_right : Option (Grid 12) := box30328_28_gram262_rightRows.map Grid.ofRows
private theorem box30328_28_gram262_right_eq : splitChild? row30328Orientation.signs box30328_28_gram262_run0 0 0 0 7 (85142843986937) true = box30328_28_gram262_right := by decide +kernel

private def box30328_28_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram262_left.bind (run row30328Orientation.signs 21 0x43b8b370b07171b0b3a0ba70a370a8b56372a072b071a051721072b571a5a172b052b271327071207210))).map Grid.toRows)
private def box30328_28_gram263_run0 : Option (Grid 12) := box30328_28_gram263_run0Rows.map Grid.ofRows
private theorem box30328_28_gram263_run0_eq : (box30328_28_gram262_left.bind (run row30328Orientation.signs 21 0x43b8b370b07171b0b3a0ba70a370a8b56372a072b071a051721072b571a5a172b052b271327071207210)) = box30328_28_gram263_run0 := by decide +kernel

private theorem box30328_28_gram263_run : box30328_28_gram262_left.bind (run row30328Orientation.signs 21 0x43b8b370b07171b0b3a0ba70a370a8b56372a072b071a051721072b571a5a172b052b271327071207210) = box30328_28_gram263_run0 :=
  box30328_28_gram263_run0_eq

private def box30328_28_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram263_run0 0 0 5 7 (-199090701332286) false).map Grid.toRows)
private def box30328_28_gram263_left : Option (Grid 12) := box30328_28_gram263_leftRows.map Grid.ofRows
private theorem box30328_28_gram263_left_eq : splitChild? row30328Orientation.signs box30328_28_gram263_run0 0 0 5 7 (-199090701332286) false = box30328_28_gram263_left := by decide +kernel

private def box30328_28_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram263_run0 0 0 5 7 (-199090701332286) true).map Grid.toRows)
private def box30328_28_gram263_right : Option (Grid 12) := box30328_28_gram263_rightRows.map Grid.ofRows
private theorem box30328_28_gram263_right_eq : splitChild? row30328Orientation.signs box30328_28_gram263_run0 0 0 5 7 (-199090701332286) true = box30328_28_gram263_right := by decide +kernel

private def box30328_28_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram263_left.bind (run row30328Orientation.signs 17 0x637086baa85353b731b7a6b0b370a3706572a072607274b1b071721072b571a5ba75))).map Grid.toRows)
private def box30328_28_gram264_run0 : Option (Grid 12) := box30328_28_gram264_run0Rows.map Grid.ofRows
private theorem box30328_28_gram264_run0_eq : (box30328_28_gram263_left.bind (run row30328Orientation.signs 17 0x637086baa85353b731b7a6b0b370a3706572a072607274b1b071721072b571a5ba75)) = box30328_28_gram264_run0 := by decide +kernel

private theorem box30328_28_gram264_run : box30328_28_gram263_left.bind (run row30328Orientation.signs 17 0x637086baa85353b731b7a6b0b370a3706572a072607274b1b071721072b571a5ba75) = box30328_28_gram264_run0 :=
  box30328_28_gram264_run0_eq

private def box30328_28_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram264_run0 0 0 0 5 (124597981196696) false).map Grid.toRows)
private def box30328_28_gram264_left : Option (Grid 12) := box30328_28_gram264_leftRows.map Grid.ofRows
private theorem box30328_28_gram264_left_eq : splitChild? row30328Orientation.signs box30328_28_gram264_run0 0 0 0 5 (124597981196696) false = box30328_28_gram264_left := by decide +kernel

private def box30328_28_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram264_run0 0 0 0 5 (124597981196696) true).map Grid.toRows)
private def box30328_28_gram264_right : Option (Grid 12) := box30328_28_gram264_rightRows.map Grid.ofRows
private theorem box30328_28_gram264_right_eq : splitChild? row30328Orientation.signs box30328_28_gram264_run0 0 0 0 5 (124597981196696) true = box30328_28_gram264_right := by decide +kernel

private def box30328_28_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram264_left.bind (run row30328Orientation.signs 32 0xa64343a2a342a432643242717461436164a963b8a43274324271a6b07483a25343828672a372a0724271b0716431423182b6748387538653a2538253a372637287326532321063b843b853b782b68653a67265726172b37063703170b25071203120b410721063b88653b0526052a05165b02150))).map Grid.toRows)
private def box30328_28_gram265_run0 : Option (Grid 12) := box30328_28_gram265_run0Rows.map Grid.ofRows
private theorem box30328_28_gram265_run0_eq : (box30328_28_gram264_left.bind (run row30328Orientation.signs 32 0xa64343a2a342a432643242717461436164a963b8a43274324271a6b07483a25343828672a372a0724271b0716431423182b6748387538653a2538253a372637287326532321063b843b853b782b68653a67265726172b37063703170b25071203120b410721063b88653b0526052a05165b02150)) = box30328_28_gram265_run0 := by decide +kernel

private def box30328_28_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram265_run0.bind (run row30328Orientation.signs 26 0xa64343a2a342a432643242717461436164a963b8a43274324271a6b07483a25343828672a372a0724271b0716431423182b67483))).map Grid.toRows)
private def box30328_28_gram265_run32 : Option (Grid 12) := box30328_28_gram265_run32Rows.map Grid.ofRows
private theorem box30328_28_gram265_run32_eq : (box30328_28_gram265_run0.bind (run row30328Orientation.signs 26 0xa64343a2a342a432643242717461436164a963b8a43274324271a6b07483a25343828672a372a0724271b0716431423182b67483)) = box30328_28_gram265_run32 := by decide +kernel

private theorem box30328_28_gram265_run : box30328_28_gram264_left.bind (run row30328Orientation.signs 58 0xa64343a2a342a432643242717461436164a963b8a43274324271a6b07483a25343828672a372a0724271b0716431423182b6748387538653a2538253a372637287326532321063b843b853b782b68653a67265726172b37063703170b25071203120b410721063b88653b0526052a05165b02150) = box30328_28_gram265_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0xa64343a2a342a432643242717461436164a963b8a43274324271a6b07483a25343828672a372a0724271b0716431423182b6748387538653a2538253a372637287326532321063b843b853b782b68653a67265726172b37063703170b25071203120b410721063b88653b0526052a05165b02150 box30328_28_gram265_run0_eq (box30328_28_gram265_run32_eq)

def box30328_28_gram265 : Tree 12 := .close 58 0xa64343a2a342a432643242717461436164a963b8a43274324271a6b07483a25343828672a372a0724271b0716431423182b6748387538653a2538253a372637287326532321063b843b853b782b68653a67265726172b37063703170b25071203120b410721063b88653b0526052a05165b02150
private theorem box30328_28_gram265_checked : box30328_28_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram264_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram265_run (by decide +kernel)

private def box30328_28_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram264_right.bind (run row30328Orientation.signs 32 0x726442a3426374a2a432427174614361643164a97482a432427174834382427143b882b674838672a372873287b0b41063b843b882b6a2538672805287324031b41043b882b686538253a3726532423140313150b41063b843b853b782738753865363724031a6b065b0b3706370b4105310321043b86572617260726052b07165b031707120b4107210b052a051405131502150))).map Grid.toRows)
private def box30328_28_gram266_run0 : Option (Grid 12) := box30328_28_gram266_run0Rows.map Grid.ofRows
private theorem box30328_28_gram266_run0_eq : (box30328_28_gram264_right.bind (run row30328Orientation.signs 32 0x726442a3426374a2a432427174614361643164a97482a432427174834382427143b882b674838672a372873287b0b41063b843b882b6a2538672805287324031b41043b882b686538253a3726532423140313150b41063b843b853b782738753865363724031a6b065b0b3706370b4105310321043b86572617260726052b07165b031707120b4107210b052a051405131502150)) = box30328_28_gram266_run0 := by decide +kernel

private def box30328_28_gram266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram266_run0.bind (run row30328Orientation.signs 32 0x726442a3426374a2a432427174614361643164a97482a432427174834382427143b882b674838672a372873287b0b41063b843b882b6a2538672805287324031b41043b882b686538253a3726532423140313150))).map Grid.toRows)
private def box30328_28_gram266_run32 : Option (Grid 12) := box30328_28_gram266_run32Rows.map Grid.ofRows
private theorem box30328_28_gram266_run32_eq : (box30328_28_gram266_run0.bind (run row30328Orientation.signs 32 0x726442a3426374a2a432427174614361643164a97482a432427174834382427143b882b674838672a372873287b0b41063b843b882b6a2538672805287324031b41043b882b686538253a3726532423140313150)) = box30328_28_gram266_run32 := by decide +kernel

private def box30328_28_gram266_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram266_run32.bind (run row30328Orientation.signs 10 0x726442a3426374a2a432427174614361643164a9))).map Grid.toRows)
private def box30328_28_gram266_run64 : Option (Grid 12) := box30328_28_gram266_run64Rows.map Grid.ofRows
private theorem box30328_28_gram266_run64_eq : (box30328_28_gram266_run32.bind (run row30328Orientation.signs 10 0x726442a3426374a2a432427174614361643164a9)) = box30328_28_gram266_run64 := by decide +kernel

private theorem box30328_28_gram266_run : box30328_28_gram264_right.bind (run row30328Orientation.signs 74 0x726442a3426374a2a432427174614361643164a97482a432427174834382427143b882b674838672a372873287b0b41063b843b882b6a2538672805287324031b41043b882b686538253a3726532423140313150b41063b843b853b782738753865363724031a6b065b0b3706370b4105310321043b86572617260726052b07165b031707120b4107210b052a051405131502150) = box30328_28_gram266_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x726442a3426374a2a432427174614361643164a97482a432427174834382427143b882b674838672a372873287b0b41063b843b882b6a2538672805287324031b41043b882b686538253a3726532423140313150b41063b843b853b782738753865363724031a6b065b0b3706370b4105310321043b86572617260726052b07165b031707120b4107210b052a051405131502150 box30328_28_gram266_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x726442a3426374a2a432427174614361643164a97482a432427174834382427143b882b674838672a372873287b0b41063b843b882b6a2538672805287324031b41043b882b686538253a3726532423140313150 box30328_28_gram266_run32_eq (box30328_28_gram266_run64_eq))

def box30328_28_gram266 : Tree 12 := .close 74 0x726442a3426374a2a432427174614361643164a97482a432427174834382427143b882b674838672a372873287b0b41063b843b882b6a2538672805287324031b41043b882b686538253a3726532423140313150b41063b843b853b782738753865363724031a6b065b0b3706370b4105310321043b86572617260726052b07165b031707120b4107210b052a051405131502150
private theorem box30328_28_gram266_checked : box30328_28_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram264_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram266_run (by decide +kernel)

def box30328_28_gram264 : Tree 12 := .split 17 0x637086baa85353b731b7a6b0b370a3706572a072607274b1b071721072b571a5ba75 0 5 (124597981196696) box30328_28_gram265 box30328_28_gram266
private theorem box30328_28_gram264_checked : box30328_28_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram263_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram264_run box30328_28_gram264_left_eq box30328_28_gram264_right_eq box30328_28_gram265_checked box30328_28_gram266_checked

private def box30328_28_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram263_right.bind (run row30328Orientation.signs 32 0x42a34263a25343a2538243826471427174616431748064a963b880b68276876565837483807386538253a37263726172607260528732a43242714031a6b063b843b882b687658653a253a37276b065b0b3706370b410741032106372a072607274b1b271b071423140313270b17031707120721053b731b772b571a5ba75))).map Grid.toRows)
private def box30328_28_gram267_run0 : Option (Grid 12) := box30328_28_gram267_run0Rows.map Grid.ofRows
private theorem box30328_28_gram267_run0_eq : (box30328_28_gram263_right.bind (run row30328Orientation.signs 32 0x42a34263a25343a2538243826471427174616431748064a963b880b68276876565837483807386538253a37263726172607260528732a43242714031a6b063b843b882b687658653a253a37276b065b0b3706370b410741032106372a072607274b1b271b071423140313270b17031707120721053b731b772b571a5ba75)) = box30328_28_gram267_run0 := by decide +kernel

private def box30328_28_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram267_run0.bind (run row30328Orientation.signs 31 0x42a34263a25343a2538243826471427174616431748064a963b880b68276876565837483807386538253a37263726172607260528732a43242714031a6b0))).map Grid.toRows)
private def box30328_28_gram267_run32 : Option (Grid 12) := box30328_28_gram267_run32Rows.map Grid.ofRows
private theorem box30328_28_gram267_run32_eq : (box30328_28_gram267_run0.bind (run row30328Orientation.signs 31 0x42a34263a25343a2538243826471427174616431748064a963b880b68276876565837483807386538253a37263726172607260528732a43242714031a6b0)) = box30328_28_gram267_run32 := by decide +kernel

private theorem box30328_28_gram267_run : box30328_28_gram263_right.bind (run row30328Orientation.signs 63 0x42a34263a25343a2538243826471427174616431748064a963b880b68276876565837483807386538253a37263726172607260528732a43242714031a6b063b843b882b687658653a253a37276b065b0b3706370b410741032106372a072607274b1b271b071423140313270b17031707120721053b731b772b571a5ba75) = box30328_28_gram267_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x42a34263a25343a2538243826471427174616431748064a963b880b68276876565837483807386538253a37263726172607260528732a43242714031a6b063b843b882b687658653a253a37276b065b0b3706370b410741032106372a072607274b1b271b071423140313270b17031707120721053b731b772b571a5ba75 box30328_28_gram267_run0_eq (box30328_28_gram267_run32_eq)

def box30328_28_gram267 : Tree 12 := .close 63 0x42a34263a25343a2538243826471427174616431748064a963b880b68276876565837483807386538253a37263726172607260528732a43242714031a6b063b843b882b687658653a253a37276b065b0b3706370b410741032106372a072607274b1b271b071423140313270b17031707120721053b731b772b571a5ba75
private theorem box30328_28_gram267_checked : box30328_28_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram263_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram267_run (by decide +kernel)

def box30328_28_gram263 : Tree 12 := .split 21 0x43b8b370b07171b0b3a0ba70a370a8b56372a072b071a051721072b571a5a172b052b271327071207210 5 7 (-199090701332286) box30328_28_gram264 box30328_28_gram267
private theorem box30328_28_gram263_checked : box30328_28_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram262_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram263_run box30328_28_gram263_left_eq box30328_28_gram263_right_eq box30328_28_gram264_checked box30328_28_gram267_checked

private theorem box30328_28_gram268_run : box30328_28_gram262_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram262_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram262_right

private def box30328_28_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram262_right 0 0 5 7 (-199090701332286) false).map Grid.toRows)
private def box30328_28_gram268_left : Option (Grid 12) := box30328_28_gram268_leftRows.map Grid.ofRows
private theorem box30328_28_gram268_left_eq : splitChild? row30328Orientation.signs box30328_28_gram262_right 0 0 5 7 (-199090701332286) false = box30328_28_gram268_left := by decide +kernel

private def box30328_28_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram262_right 0 0 5 7 (-199090701332286) true).map Grid.toRows)
private def box30328_28_gram268_right : Option (Grid 12) := box30328_28_gram268_rightRows.map Grid.ofRows
private theorem box30328_28_gram268_right_eq : splitChild? row30328Orientation.signs box30328_28_gram262_right 0 0 5 7 (-199090701332286) true = box30328_28_gram268_right := by decide +kernel

private def box30328_28_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram268_left.bind (run row30328Orientation.signs 15 0x72b571a5b0a5a051b3a0a370a8b5a1b5a0b5b0a5ba75b052b27172507150))).map Grid.toRows)
private def box30328_28_gram269_run0 : Option (Grid 12) := box30328_28_gram269_run0Rows.map Grid.ofRows
private theorem box30328_28_gram269_run0_eq : (box30328_28_gram268_left.bind (run row30328Orientation.signs 15 0x72b571a5b0a5a051b3a0a370a8b5a1b5a0b5b0a5ba75b052b27172507150)) = box30328_28_gram269_run0 := by decide +kernel

private theorem box30328_28_gram269_run : box30328_28_gram268_left.bind (run row30328Orientation.signs 15 0x72b571a5b0a5a051b3a0a370a8b5a1b5a0b5b0a5ba75b052b27172507150) = box30328_28_gram269_run0 :=
  box30328_28_gram269_run0_eq

private def box30328_28_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram269_run0 0 0 0 7 (90779292159760) false).map Grid.toRows)
private def box30328_28_gram269_left : Option (Grid 12) := box30328_28_gram269_leftRows.map Grid.ofRows
private theorem box30328_28_gram269_left_eq : splitChild? row30328Orientation.signs box30328_28_gram269_run0 0 0 0 7 (90779292159760) false = box30328_28_gram269_left := by decide +kernel

private def box30328_28_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram269_run0 0 0 0 7 (90779292159760) true).map Grid.toRows)
private def box30328_28_gram269_right : Option (Grid 12) := box30328_28_gram269_rightRows.map Grid.ofRows
private theorem box30328_28_gram269_right_eq : splitChild? row30328Orientation.signs box30328_28_gram269_run0 0 0 0 7 (90779292159760) true = box30328_28_gram269_right := by decide +kernel

private def box30328_28_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram269_left.bind (run row30328Orientation.signs 5 0x8073875353b731b7b370))).map Grid.toRows)
private def box30328_28_gram270_run0 : Option (Grid 12) := box30328_28_gram270_run0Rows.map Grid.ofRows
private theorem box30328_28_gram270_run0_eq : (box30328_28_gram269_left.bind (run row30328Orientation.signs 5 0x8073875353b731b7b370)) = box30328_28_gram270_run0 := by decide +kernel

private theorem box30328_28_gram270_run : box30328_28_gram269_left.bind (run row30328Orientation.signs 5 0x8073875353b731b7b370) = box30328_28_gram270_run0 :=
  box30328_28_gram270_run0_eq

private def box30328_28_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram270_run0 0 0 0 5 (124597981196696) false).map Grid.toRows)
private def box30328_28_gram270_left : Option (Grid 12) := box30328_28_gram270_leftRows.map Grid.ofRows
private theorem box30328_28_gram270_left_eq : splitChild? row30328Orientation.signs box30328_28_gram270_run0 0 0 0 5 (124597981196696) false = box30328_28_gram270_left := by decide +kernel

private def box30328_28_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram270_run0 0 0 0 5 (124597981196696) true).map Grid.toRows)
private def box30328_28_gram270_right : Option (Grid 12) := box30328_28_gram270_rightRows.map Grid.ofRows
private theorem box30328_28_gram270_right_eq : splitChild? row30328Orientation.signs box30328_28_gram270_run0 0 0 0 5 (124597981196696) true = box30328_28_gram270_right := by decide +kernel

private def box30328_28_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram270_left.bind (run row30328Orientation.signs 32 0x42a34263436164a9a632a43242716431748063b88765748386534382a372805287326532427163b843b882b67483a2538672873282b68653b41086baa8538253a372637242314031a6b065b0637082305310321043b853b7657261726072b3703170b25071203120b410721031b771a5b0a5b052a051a1502150))).map Grid.toRows)
private def box30328_28_gram271_run0 : Option (Grid 12) := box30328_28_gram271_run0Rows.map Grid.ofRows
private theorem box30328_28_gram271_run0_eq : (box30328_28_gram270_left.bind (run row30328Orientation.signs 32 0x42a34263436164a9a632a43242716431748063b88765748386534382a372805287326532427163b843b882b67483a2538672873282b68653b41086baa8538253a372637242314031a6b065b0637082305310321043b853b7657261726072b3703170b25071203120b410721031b771a5b0a5b052a051a1502150)) = box30328_28_gram271_run0 := by decide +kernel

private def box30328_28_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram271_run0.bind (run row30328Orientation.signs 29 0x42a34263436164a9a632a43242716431748063b88765748386534382a372805287326532427163b843b882b67483a2538672873282b68653b410))).map Grid.toRows)
private def box30328_28_gram271_run32 : Option (Grid 12) := box30328_28_gram271_run32Rows.map Grid.ofRows
private theorem box30328_28_gram271_run32_eq : (box30328_28_gram271_run0.bind (run row30328Orientation.signs 29 0x42a34263436164a9a632a43242716431748063b88765748386534382a372805287326532427163b843b882b67483a2538672873282b68653b410)) = box30328_28_gram271_run32 := by decide +kernel

private theorem box30328_28_gram271_run : box30328_28_gram270_left.bind (run row30328Orientation.signs 61 0x42a34263436164a9a632a43242716431748063b88765748386534382a372805287326532427163b843b882b67483a2538672873282b68653b41086baa8538253a372637242314031a6b065b0637082305310321043b853b7657261726072b3703170b25071203120b410721031b771a5b0a5b052a051a1502150) = box30328_28_gram271_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x42a34263436164a9a632a43242716431748063b88765748386534382a372805287326532427163b843b882b67483a2538672873282b68653b41086baa8538253a372637242314031a6b065b0637082305310321043b853b7657261726072b3703170b25071203120b410721031b771a5b0a5b052a051a1502150 box30328_28_gram271_run0_eq (box30328_28_gram271_run32_eq)

def box30328_28_gram271 : Tree 12 := .close 61 0x42a34263436164a9a632a43242716431748063b88765748386534382a372805287326532427163b843b882b67483a2538672873282b68653b41086baa8538253a372637242314031a6b065b0637082305310321043b853b7657261726072b3703170b25071203120b410721031b771a5b0a5b052a051a1502150
private theorem box30328_28_gram271_checked : box30328_28_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram270_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram271_run (by decide +kernel)

private def box30328_28_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram270_right.bind (run row30328Orientation.signs 32 0x42a34263436164a963b8a4324271643174808730748386534382a3728052427163b882b6748386538732653242314031315063b843b853b782b68653a2538253a3726372a6b065b086a0b3708230b4103210a0b5b0a58073a8538753a67261726072b05253703170725071502150))).map Grid.toRows)
private def box30328_28_gram272_run0 : Option (Grid 12) := box30328_28_gram272_run0Rows.map Grid.ofRows
private theorem box30328_28_gram272_run0_eq : (box30328_28_gram270_right.bind (run row30328Orientation.signs 32 0x42a34263436164a963b8a4324271643174808730748386534382a3728052427163b882b6748386538732653242314031315063b843b853b782b68653a2538253a3726372a6b065b086a0b3708230b4103210a0b5b0a58073a8538753a67261726072b05253703170725071502150)) = box30328_28_gram272_run0 := by decide +kernel

private def box30328_28_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram272_run0.bind (run row30328Orientation.signs 23 0x42a34263436164a963b8a4324271643174808730748386534382a3728052427163b882b674838653873265324231))).map Grid.toRows)
private def box30328_28_gram272_run32 : Option (Grid 12) := box30328_28_gram272_run32Rows.map Grid.ofRows
private theorem box30328_28_gram272_run32_eq : (box30328_28_gram272_run0.bind (run row30328Orientation.signs 23 0x42a34263436164a963b8a4324271643174808730748386534382a3728052427163b882b674838653873265324231)) = box30328_28_gram272_run32 := by decide +kernel

private theorem box30328_28_gram272_run : box30328_28_gram270_right.bind (run row30328Orientation.signs 55 0x42a34263436164a963b8a4324271643174808730748386534382a3728052427163b882b6748386538732653242314031315063b843b853b782b68653a2538253a3726372a6b065b086a0b3708230b4103210a0b5b0a58073a8538753a67261726072b05253703170725071502150) = box30328_28_gram272_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x42a34263436164a963b8a4324271643174808730748386534382a3728052427163b882b6748386538732653242314031315063b843b853b782b68653a2538253a3726372a6b065b086a0b3708230b4103210a0b5b0a58073a8538753a67261726072b05253703170725071502150 box30328_28_gram272_run0_eq (box30328_28_gram272_run32_eq)

def box30328_28_gram272 : Tree 12 := .close 55 0x42a34263436164a963b8a4324271643174808730748386534382a3728052427163b882b6748386538732653242314031315063b843b853b782b68653a2538253a3726372a6b065b086a0b3708230b4103210a0b5b0a58073a8538753a67261726072b05253703170725071502150
private theorem box30328_28_gram272_checked : box30328_28_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram270_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram272_run (by decide +kernel)

def box30328_28_gram270 : Tree 12 := .split 5 0x8073875353b731b7b370 0 5 (124597981196696) box30328_28_gram271 box30328_28_gram272
private theorem box30328_28_gram270_checked : box30328_28_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram269_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram270_run box30328_28_gram270_left_eq box30328_28_gram270_right_eq box30328_28_gram271_checked box30328_28_gram272_checked

private def box30328_28_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram269_right.bind (run row30328Orientation.signs 11 0x8230321080738753317053b731b7b370537071507230))).map Grid.toRows)
private def box30328_28_gram273_run0 : Option (Grid 12) := box30328_28_gram273_run0Rows.map Grid.ofRows
private theorem box30328_28_gram273_run0_eq : (box30328_28_gram269_right.bind (run row30328Orientation.signs 11 0x8230321080738753317053b731b7b370537071507230)) = box30328_28_gram273_run0 := by decide +kernel

private theorem box30328_28_gram273_run : box30328_28_gram269_right.bind (run row30328Orientation.signs 11 0x8230321080738753317053b731b7b370537071507230) = box30328_28_gram273_run0 :=
  box30328_28_gram273_run0_eq

private def box30328_28_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram273_run0 0 0 0 5 (124597981196696) false).map Grid.toRows)
private def box30328_28_gram273_left : Option (Grid 12) := box30328_28_gram273_leftRows.map Grid.ofRows
private theorem box30328_28_gram273_left_eq : splitChild? row30328Orientation.signs box30328_28_gram273_run0 0 0 0 5 (124597981196696) false = box30328_28_gram273_left := by decide +kernel

private def box30328_28_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram273_run0 0 0 0 5 (124597981196696) true).map Grid.toRows)
private def box30328_28_gram273_right : Option (Grid 12) := box30328_28_gram273_rightRows.map Grid.ofRows
private theorem box30328_28_gram273_right_eq : splitChild? row30328Orientation.signs box30328_28_gram273_run0 0 0 0 5 (124597981196696) true = box30328_28_gram273_right := by decide +kernel

private def box30328_28_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram273_left.bind (run row30328Orientation.signs 32 0x42a342634361643164a963b8a4324271748074834382867280528732a63242714231403163b843b882b6748380738672a3728732b41043b882b68653a253825365b086a0b25031203210b0a5a853a672a372637261726072b052a0515370725071502150))).map Grid.toRows)
private def box30328_28_gram274_run0 : Option (Grid 12) := box30328_28_gram274_run0Rows.map Grid.ofRows
private theorem box30328_28_gram274_run0_eq : (box30328_28_gram273_left.bind (run row30328Orientation.signs 32 0x42a342634361643164a963b8a4324271748074834382867280528732a63242714231403163b843b882b6748380738672a3728732b41043b882b68653a253825365b086a0b25031203210b0a5a853a672a372637261726072b052a0515370725071502150)) = box30328_28_gram274_run0 := by decide +kernel

private def box30328_28_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram274_run0.bind (run row30328Orientation.signs 18 0x42a342634361643164a963b8a4324271748074834382867280528732a632427142314031))).map Grid.toRows)
private def box30328_28_gram274_run32 : Option (Grid 12) := box30328_28_gram274_run32Rows.map Grid.ofRows
private theorem box30328_28_gram274_run32_eq : (box30328_28_gram274_run0.bind (run row30328Orientation.signs 18 0x42a342634361643164a963b8a4324271748074834382867280528732a632427142314031)) = box30328_28_gram274_run32 := by decide +kernel

private theorem box30328_28_gram274_run : box30328_28_gram273_left.bind (run row30328Orientation.signs 50 0x42a342634361643164a963b8a4324271748074834382867280528732a63242714231403163b843b882b6748380738672a3728732b41043b882b68653a253825365b086a0b25031203210b0a5a853a672a372637261726072b052a0515370725071502150) = box30328_28_gram274_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x42a342634361643164a963b8a4324271748074834382867280528732a63242714231403163b843b882b6748380738672a3728732b41043b882b68653a253825365b086a0b25031203210b0a5a853a672a372637261726072b052a0515370725071502150 box30328_28_gram274_run0_eq (box30328_28_gram274_run32_eq)

def box30328_28_gram274 : Tree 12 := .close 50 0x42a342634361643164a963b8a4324271748074834382867280528732a63242714231403163b843b882b6748380738672a3728732b41043b882b68653a253825365b086a0b25031203210b0a5a853a672a372637261726072b052a0515370725071502150
private theorem box30328_28_gram274_checked : box30328_28_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram273_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram274_run (by decide +kernel)

private def box30328_28_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram273_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram275_run0 : Option (Grid 12) := box30328_28_gram275_run0Rows.map Grid.ofRows
private theorem box30328_28_gram275_run0_eq : (box30328_28_gram273_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram275_run0 := by decide +kernel

private theorem box30328_28_gram275_run : box30328_28_gram273_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram275_run0 :=
  box30328_28_gram275_run0_eq

def box30328_28_gram275 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram275_checked : box30328_28_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram273_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram275_run (by decide +kernel)

def box30328_28_gram273 : Tree 12 := .split 11 0x8230321080738753317053b731b7b370537071507230 0 5 (124597981196696) box30328_28_gram274 box30328_28_gram275
private theorem box30328_28_gram273_checked : box30328_28_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram269_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram273_run box30328_28_gram273_left_eq box30328_28_gram273_right_eq box30328_28_gram274_checked box30328_28_gram275_checked

def box30328_28_gram269 : Tree 12 := .split 15 0x72b571a5b0a5a051b3a0a370a8b5a1b5a0b5b0a5ba75b052b27172507150 0 7 (90779292159760) box30328_28_gram270 box30328_28_gram273
private theorem box30328_28_gram269_checked : box30328_28_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram268_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram269_run box30328_28_gram269_left_eq box30328_28_gram269_right_eq box30328_28_gram270_checked box30328_28_gram273_checked

private def box30328_28_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram268_right.bind (run row30328Orientation.signs 32 0x43b865b063b865a286baa8538753a2538253a3728230321053b780738753a6b0b370317053b731b7a672a072607274b1b071b3a0a370721072b571a5a172a072b052b271b071a05171207210a8b572b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_28_gram276_run0 : Option (Grid 12) := box30328_28_gram276_run0Rows.map Grid.ofRows
private theorem box30328_28_gram276_run0_eq : (box30328_28_gram268_right.bind (run row30328Orientation.signs 32 0x43b865b063b865a286baa8538753a2538253a3728230321053b780738753a6b0b370317053b731b7a672a072607274b1b071b3a0a370721072b571a5a172a072b052b271b071a05171207210a8b572b5a1b5b2a571a5ba75)) = box30328_28_gram276_run0 := by decide +kernel

private def box30328_28_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram276_run0.bind (run row30328Orientation.signs 12 0x43b865b063b865a286baa8538753a2538253a37282303210))).map Grid.toRows)
private def box30328_28_gram276_run32 : Option (Grid 12) := box30328_28_gram276_run32Rows.map Grid.ofRows
private theorem box30328_28_gram276_run32_eq : (box30328_28_gram276_run0.bind (run row30328Orientation.signs 12 0x43b865b063b865a286baa8538753a2538253a37282303210)) = box30328_28_gram276_run32 := by decide +kernel

private theorem box30328_28_gram276_run : box30328_28_gram268_right.bind (run row30328Orientation.signs 44 0x43b865b063b865a286baa8538753a2538253a3728230321053b780738753a6b0b370317053b731b7a672a072607274b1b071b3a0a370721072b571a5a172a072b052b271b071a05171207210a8b572b5a1b5b2a571a5ba75) = box30328_28_gram276_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x43b865b063b865a286baa8538753a2538253a3728230321053b780738753a6b0b370317053b731b7a672a072607274b1b071b3a0a370721072b571a5a172a072b052b271b071a05171207210a8b572b5a1b5b2a571a5ba75 box30328_28_gram276_run0_eq (box30328_28_gram276_run32_eq)

private def box30328_28_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram276_run32 0 0 0 7 (90779292159760) false).map Grid.toRows)
private def box30328_28_gram276_left : Option (Grid 12) := box30328_28_gram276_leftRows.map Grid.ofRows
private theorem box30328_28_gram276_left_eq : splitChild? row30328Orientation.signs box30328_28_gram276_run32 0 0 0 7 (90779292159760) false = box30328_28_gram276_left := by decide +kernel

private def box30328_28_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram276_run32 0 0 0 7 (90779292159760) true).map Grid.toRows)
private def box30328_28_gram276_right : Option (Grid 12) := box30328_28_gram276_rightRows.map Grid.ofRows
private theorem box30328_28_gram276_right_eq : splitChild? row30328Orientation.signs box30328_28_gram276_run32 0 0 0 7 (90779292159760) true = box30328_28_gram276_right := by decide +kernel

private def box30328_28_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram276_left.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a853a25343a2a48253824382a83264714271748064a963b8827674838073a25353828672a372876280528732a43243b882b68653a2538253a37263724271a6b065b0b41074105310321063b853b7867363726172a07260728732b0714031b370317071207210))).map Grid.toRows)
private def box30328_28_gram277_run0 : Option (Grid 12) := box30328_28_gram277_run0Rows.map Grid.ofRows
private theorem box30328_28_gram277_run0_eq : (box30328_28_gram276_left.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a853a25343a2a48253824382a83264714271748064a963b8827674838073a25353828672a372876280528732a43243b882b68653a2538253a37263724271a6b065b0b41074105310321063b853b7867363726172a07260728732b0714031b370317071207210)) = box30328_28_gram277_run0 := by decide +kernel

private def box30328_28_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram277_run0.bind (run row30328Orientation.signs 23 0x21a5a28442a34263a853a25343a2a48253824382a83264714271748064a963b8827674838073a25353828672a372))).map Grid.toRows)
private def box30328_28_gram277_run32 : Option (Grid 12) := box30328_28_gram277_run32Rows.map Grid.ofRows
private theorem box30328_28_gram277_run32_eq : (box30328_28_gram277_run0.bind (run row30328Orientation.signs 23 0x21a5a28442a34263a853a25343a2a48253824382a83264714271748064a963b8827674838073a25353828672a372)) = box30328_28_gram277_run32 := by decide +kernel

private theorem box30328_28_gram277_run : box30328_28_gram276_left.bind (run row30328Orientation.signs 55 0x21a5a28442a34263a853a25343a2a48253824382a83264714271748064a963b8827674838073a25353828672a372876280528732a43243b882b68653a2538253a37263724271a6b065b0b41074105310321063b853b7867363726172a07260728732b0714031b370317071207210) = box30328_28_gram277_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x21a5a28442a34263a853a25343a2a48253824382a83264714271748064a963b8827674838073a25353828672a372876280528732a43243b882b68653a2538253a37263724271a6b065b0b41074105310321063b853b7867363726172a07260728732b0714031b370317071207210 box30328_28_gram277_run0_eq (box30328_28_gram277_run32_eq)

def box30328_28_gram277 : Tree 12 := .close 55 0x21a5a28442a34263a853a25343a2a48253824382a83264714271748064a963b8827674838073a25353828672a372876280528732a43243b882b68653a2538253a37263724271a6b065b0b41074105310321063b853b7867363726172a07260728732b0714031b370317071207210
private theorem box30328_28_gram277_checked : box30328_28_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram276_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram277_run (by decide +kernel)

private def box30328_28_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram276_right.bind (run row30328Orientation.signs 32 0x8520827676857285807386535382805287328532653263b865878276876586538732653263b8658782768672873282b686538253637286a0321053b78073b3703170))).map Grid.toRows)
private def box30328_28_gram278_run0 : Option (Grid 12) := box30328_28_gram278_run0Rows.map Grid.ofRows
private theorem box30328_28_gram278_run0_eq : (box30328_28_gram276_right.bind (run row30328Orientation.signs 32 0x8520827676857285807386535382805287328532653263b865878276876586538732653263b8658782768672873282b686538253637286a0321053b78073b3703170)) = box30328_28_gram278_run0 := by decide +kernel

private def box30328_28_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram278_run0.bind (run row30328Orientation.signs 1 0x8520))).map Grid.toRows)
private def box30328_28_gram278_run32 : Option (Grid 12) := box30328_28_gram278_run32Rows.map Grid.ofRows
private theorem box30328_28_gram278_run32_eq : (box30328_28_gram278_run0.bind (run row30328Orientation.signs 1 0x8520)) = box30328_28_gram278_run32 := by decide +kernel

private theorem box30328_28_gram278_run : box30328_28_gram276_right.bind (run row30328Orientation.signs 33 0x8520827676857285807386535382805287328532653263b865878276876586538732653263b8658782768672873282b686538253637286a0321053b78073b3703170) = box30328_28_gram278_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x8520827676857285807386535382805287328532653263b865878276876586538732653263b8658782768672873282b686538253637286a0321053b78073b3703170 box30328_28_gram278_run0_eq (box30328_28_gram278_run32_eq)

def box30328_28_gram278 : Tree 12 := .close 33 0x8520827676857285807386535382805287328532653263b865878276876586538732653263b8658782768672873282b686538253637286a0321053b78073b3703170
private theorem box30328_28_gram278_checked : box30328_28_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram276_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram278_run (by decide +kernel)

def box30328_28_gram276 : Tree 12 := .split 44 0x43b865b063b865a286baa8538753a2538253a3728230321053b780738753a6b0b370317053b731b7a672a072607274b1b071b3a0a370721072b571a5a172a072b052b271b071a05171207210a8b572b5a1b5b2a571a5ba75 0 7 (90779292159760) box30328_28_gram277 box30328_28_gram278
private theorem box30328_28_gram276_checked : box30328_28_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram268_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram276_run box30328_28_gram276_left_eq box30328_28_gram276_right_eq box30328_28_gram277_checked box30328_28_gram278_checked

def box30328_28_gram268 : Tree 12 := .split 0 0x0 5 7 (-199090701332286) box30328_28_gram269 box30328_28_gram276
private theorem box30328_28_gram268_checked : box30328_28_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram262_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram268_run box30328_28_gram268_left_eq box30328_28_gram268_right_eq box30328_28_gram269_checked box30328_28_gram276_checked

def box30328_28_gram262 : Tree 12 := .split 4 0x4210b0a5a0512150 0 7 (85142843986937) box30328_28_gram263 box30328_28_gram268
theorem box30328_28_gram262_checked : box30328_28_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram261_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram262_run box30328_28_gram262_left_eq box30328_28_gram262_right_eq box30328_28_gram263_checked box30328_28_gram268_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
