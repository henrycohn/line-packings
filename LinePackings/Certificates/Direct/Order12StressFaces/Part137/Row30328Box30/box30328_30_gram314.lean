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
private theorem box30328_30_gram314_run : box30328_30_gram304_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram304_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram304_right

private def box30328_30_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram304_right 0 0 5 7 (-199598293162056) false).map Grid.toRows)
private def box30328_30_gram314_left : Option (Grid 12) := box30328_30_gram314_leftRows.map Grid.ofRows
private theorem box30328_30_gram314_left_eq : splitChild? row30328Orientation.signs box30328_30_gram304_right 0 0 5 7 (-199598293162056) false = box30328_30_gram314_left := by decide +kernel

private def box30328_30_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram304_right 0 0 5 7 (-199598293162056) true).map Grid.toRows)
private def box30328_30_gram314_right : Option (Grid 12) := box30328_30_gram314_rightRows.map Grid.ofRows
private theorem box30328_30_gram314_right_eq : splitChild? row30328Orientation.signs box30328_30_gram304_right 0 0 5 7 (-199598293162056) true = box30328_30_gram314_right := by decide +kernel

private def box30328_30_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram314_left.bind (run row30328Orientation.signs 14 0x72b571a5b3a0a37074b1a051a120a8b5a0b5ba75b052b27172507150))).map Grid.toRows)
private def box30328_30_gram315_run0 : Option (Grid 12) := box30328_30_gram315_run0Rows.map Grid.ofRows
private theorem box30328_30_gram315_run0_eq : (box30328_30_gram314_left.bind (run row30328Orientation.signs 14 0x72b571a5b3a0a37074b1a051a120a8b5a0b5ba75b052b27172507150)) = box30328_30_gram315_run0 := by decide +kernel

private theorem box30328_30_gram315_run : box30328_30_gram314_left.bind (run row30328Orientation.signs 14 0x72b571a5b3a0a37074b1a051a120a8b5a0b5ba75b052b27172507150) = box30328_30_gram315_run0 :=
  box30328_30_gram315_run0_eq

private def box30328_30_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram315_run0 0 0 0 5 (125308936066736) false).map Grid.toRows)
private def box30328_30_gram315_left : Option (Grid 12) := box30328_30_gram315_leftRows.map Grid.ofRows
private theorem box30328_30_gram315_left_eq : splitChild? row30328Orientation.signs box30328_30_gram315_run0 0 0 0 5 (125308936066736) false = box30328_30_gram315_left := by decide +kernel

private def box30328_30_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram315_run0 0 0 0 5 (125308936066736) true).map Grid.toRows)
private def box30328_30_gram315_right : Option (Grid 12) := box30328_30_gram315_rightRows.map Grid.ofRows
private theorem box30328_30_gram315_right_eq : splitChild? row30328Orientation.signs box30328_30_gram315_run0 0 0 0 5 (125308936066736) true = box30328_30_gram315_right := by decide +kernel

private def box30328_30_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram315_left.bind (run row30328Orientation.signs 9 0x43b8b370312031b7b0a5b052a05171502150))).map Grid.toRows)
private def box30328_30_gram316_run0 : Option (Grid 12) := box30328_30_gram316_run0Rows.map Grid.ofRows
private theorem box30328_30_gram316_run0_eq : (box30328_30_gram315_left.bind (run row30328Orientation.signs 9 0x43b8b370312031b7b0a5b052a05171502150)) = box30328_30_gram316_run0 := by decide +kernel

private theorem box30328_30_gram316_run : box30328_30_gram315_left.bind (run row30328Orientation.signs 9 0x43b8b370312031b7b0a5b052a05171502150) = box30328_30_gram316_run0 :=
  box30328_30_gram316_run0_eq

private def box30328_30_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram316_run0 0 0 0 7 (91626854615041) false).map Grid.toRows)
private def box30328_30_gram316_left : Option (Grid 12) := box30328_30_gram316_leftRows.map Grid.ofRows
private theorem box30328_30_gram316_left_eq : splitChild? row30328Orientation.signs box30328_30_gram316_run0 0 0 0 7 (91626854615041) false = box30328_30_gram316_left := by decide +kernel

private def box30328_30_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram316_run0 0 0 0 7 (91626854615041) true).map Grid.toRows)
private def box30328_30_gram316_right : Option (Grid 12) := box30328_30_gram316_rightRows.map Grid.ofRows
private theorem box30328_30_gram316_right_eq : splitChild? row30328Orientation.signs box30328_30_gram316_run0 0 0 0 7 (91626854615041) true = box30328_30_gram316_right := by decide +kernel

private def box30328_30_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram316_left.bind (run row30328Orientation.signs 8 0x86baa85365b053b7a6726072b3707250))).map Grid.toRows)
private def box30328_30_gram317_run0 : Option (Grid 12) := box30328_30_gram317_run0Rows.map Grid.ofRows
private theorem box30328_30_gram317_run0_eq : (box30328_30_gram316_left.bind (run row30328Orientation.signs 8 0x86baa85365b053b7a6726072b3707250)) = box30328_30_gram317_run0 := by decide +kernel

private theorem box30328_30_gram317_run : box30328_30_gram316_left.bind (run row30328Orientation.signs 8 0x86baa85365b053b7a6726072b3707250) = box30328_30_gram317_run0 :=
  box30328_30_gram317_run0_eq

private def box30328_30_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram317_run0 0 0 5 7 (-204556216429014) false).map Grid.toRows)
private def box30328_30_gram317_left : Option (Grid 12) := box30328_30_gram317_leftRows.map Grid.ofRows
private theorem box30328_30_gram317_left_eq : splitChild? row30328Orientation.signs box30328_30_gram317_run0 0 0 5 7 (-204556216429014) false = box30328_30_gram317_left := by decide +kernel

private def box30328_30_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram317_run0 0 0 5 7 (-204556216429014) true).map Grid.toRows)
private def box30328_30_gram317_right : Option (Grid 12) := box30328_30_gram317_rightRows.map Grid.ofRows
private theorem box30328_30_gram317_right_eq : splitChild? row30328Orientation.signs box30328_30_gram317_run0 0 0 5 7 (-204556216429014) true = box30328_30_gram317_right := by decide +kernel

private def box30328_30_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram317_left.bind (run row30328Orientation.signs 32 0xa432427174614361748064a963b88653a253a4824382a37263728052a832873285326532a432427142314031a6b03150321063b843b853b782b674838653a2538253a3726372617260728732653274b1b3703170a2508230b410321063b853b782b672b5a0b571a5b0a5ba758073a8538753865365726372403153703270317072507150))).map Grid.toRows)
private def box30328_30_gram318_run0 : Option (Grid 12) := box30328_30_gram318_run0Rows.map Grid.ofRows
private theorem box30328_30_gram318_run0_eq : (box30328_30_gram317_left.bind (run row30328Orientation.signs 32 0xa432427174614361748064a963b88653a253a4824382a37263728052a832873285326532a432427142314031a6b03150321063b843b853b782b674838653a2538253a3726372617260728732653274b1b3703170a2508230b410321063b853b782b672b5a0b571a5b0a5ba758073a8538753865365726372403153703270317072507150)) = box30328_30_gram318_run0 := by decide +kernel

private def box30328_30_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram318_run0.bind (run row30328Orientation.signs 32 0xa432427174614361748064a963b88653a253a4824382a37263728052a832873285326532a432427142314031a6b03150321063b843b853b782b674838653a2538253a372))).map Grid.toRows)
private def box30328_30_gram318_run32 : Option (Grid 12) := box30328_30_gram318_run32Rows.map Grid.ofRows
private theorem box30328_30_gram318_run32_eq : (box30328_30_gram318_run0.bind (run row30328Orientation.signs 32 0xa432427174614361748064a963b88653a253a4824382a37263728052a832873285326532a432427142314031a6b03150321063b843b853b782b674838653a2538253a372)) = box30328_30_gram318_run32 := by decide +kernel

private def box30328_30_gram318_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram318_run32.bind (run row30328Orientation.signs 2 0xa4324271))).map Grid.toRows)
private def box30328_30_gram318_run64 : Option (Grid 12) := box30328_30_gram318_run64Rows.map Grid.ofRows
private theorem box30328_30_gram318_run64_eq : (box30328_30_gram318_run32.bind (run row30328Orientation.signs 2 0xa4324271)) = box30328_30_gram318_run64 := by decide +kernel

private theorem box30328_30_gram318_run : box30328_30_gram317_left.bind (run row30328Orientation.signs 66 0xa432427174614361748064a963b88653a253a4824382a37263728052a832873285326532a432427142314031a6b03150321063b843b853b782b674838653a2538253a3726372617260728732653274b1b3703170a2508230b410321063b853b782b672b5a0b571a5b0a5ba758073a8538753865365726372403153703270317072507150) = box30328_30_gram318_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0xa432427174614361748064a963b88653a253a4824382a37263728052a832873285326532a432427142314031a6b03150321063b843b853b782b674838653a2538253a3726372617260728732653274b1b3703170a2508230b410321063b853b782b672b5a0b571a5b0a5ba758073a8538753865365726372403153703270317072507150 box30328_30_gram318_run0_eq (run_from_eq row30328Orientation.signs 32 2 0xa432427174614361748064a963b88653a253a4824382a37263728052a832873285326532a432427142314031a6b03150321063b843b853b782b674838653a2538253a372 box30328_30_gram318_run32_eq (box30328_30_gram318_run64_eq))

def box30328_30_gram318 : Tree 12 := .close 66 0xa432427174614361748064a963b88653a253a4824382a37263728052a832873285326532a432427142314031a6b03150321063b843b853b782b674838653a2538253a3726372617260728732653274b1b3703170a2508230b410321063b853b782b672b5a0b571a5b0a5ba758073a8538753865365726372403153703270317072507150
private theorem box30328_30_gram318_checked : box30328_30_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram317_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram318_run (by decide +kernel)

private def box30328_30_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram317_right.bind (run row30328Orientation.signs 32 0xa64343a2a372a342a43264324271746143616431748064a963b874838073a253a48243828672a3728762a832873282b6a8538653a2538253a37263726532a4324271a6b074105310321063b853b782b68653a672657263726172607274b14231403165b0b370327031707120b210721086baa3b753b772b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_30_gram319_run0 : Option (Grid 12) := box30328_30_gram319_run0Rows.map Grid.ofRows
private theorem box30328_30_gram319_run0_eq : (box30328_30_gram317_right.bind (run row30328Orientation.signs 32 0xa64343a2a372a342a43264324271746143616431748064a963b874838073a253a48243828672a3728762a832873282b6a8538653a2538253a37263726532a4324271a6b074105310321063b853b782b68653a672657263726172607274b14231403165b0b370327031707120b210721086baa3b753b772b5a0b571a5b0a5ba75)) = box30328_30_gram319_run0 := by decide +kernel

private def box30328_30_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram319_run0.bind (run row30328Orientation.signs 32 0xa64343a2a372a342a43264324271746143616431748064a963b874838073a253a48243828672a3728762a832873282b6a8538653a2538253a37263726532a432))).map Grid.toRows)
private def box30328_30_gram319_run32 : Option (Grid 12) := box30328_30_gram319_run32Rows.map Grid.ofRows
private theorem box30328_30_gram319_run32_eq : (box30328_30_gram319_run0.bind (run row30328Orientation.signs 32 0xa64343a2a372a342a43264324271746143616431748064a963b874838073a253a48243828672a3728762a832873282b6a8538653a2538253a37263726532a432)) = box30328_30_gram319_run32 := by decide +kernel

private theorem box30328_30_gram319_run : box30328_30_gram317_right.bind (run row30328Orientation.signs 64 0xa64343a2a372a342a43264324271746143616431748064a963b874838073a253a48243828672a3728762a832873282b6a8538653a2538253a37263726532a4324271a6b074105310321063b853b782b68653a672657263726172607274b14231403165b0b370327031707120b210721086baa3b753b772b5a0b571a5b0a5ba75) = box30328_30_gram319_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0xa64343a2a372a342a43264324271746143616431748064a963b874838073a253a48243828672a3728762a832873282b6a8538653a2538253a37263726532a4324271a6b074105310321063b853b782b68653a672657263726172607274b14231403165b0b370327031707120b210721086baa3b753b772b5a0b571a5b0a5ba75 box30328_30_gram319_run0_eq (box30328_30_gram319_run32_eq)

def box30328_30_gram319 : Tree 12 := .close 64 0xa64343a2a372a342a43264324271746143616431748064a963b874838073a253a48243828672a3728762a832873282b6a8538653a2538253a37263726532a4324271a6b074105310321063b853b782b68653a672657263726172607274b14231403165b0b370327031707120b210721086baa3b753b772b5a0b571a5b0a5ba75
private theorem box30328_30_gram319_checked : box30328_30_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram317_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram319_run (by decide +kernel)

def box30328_30_gram317 : Tree 12 := .split 8 0x86baa85365b053b7a6726072b3707250 5 7 (-204556216429014) box30328_30_gram318 box30328_30_gram319
private theorem box30328_30_gram317_checked : box30328_30_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram316_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram317_run box30328_30_gram317_left_eq box30328_30_gram317_right_eq box30328_30_gram318_checked box30328_30_gram319_checked

private def box30328_30_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram316_right.bind (run row30328Orientation.signs 32 0x42a342634361643164a9a632a4324271748063b87483a25343828672a37280528732427182b67483a2538672a37287324231403143b882b686538253637265b086a0b410321082738073a853875361726072537032703170725071507230))).map Grid.toRows)
private def box30328_30_gram320_run0 : Option (Grid 12) := box30328_30_gram320_run0Rows.map Grid.ofRows
private theorem box30328_30_gram320_run0_eq : (box30328_30_gram316_right.bind (run row30328Orientation.signs 32 0x42a342634361643164a9a632a4324271748063b87483a25343828672a37280528732427182b67483a2538672a37287324231403143b882b686538253637265b086a0b410321082738073a853875361726072537032703170725071507230)) = box30328_30_gram320_run0 := by decide +kernel

private def box30328_30_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram320_run0.bind (run row30328Orientation.signs 15 0x42a342634361643164a9a632a4324271748063b87483a25343828672a372))).map Grid.toRows)
private def box30328_30_gram320_run32 : Option (Grid 12) := box30328_30_gram320_run32Rows.map Grid.ofRows
private theorem box30328_30_gram320_run32_eq : (box30328_30_gram320_run0.bind (run row30328Orientation.signs 15 0x42a342634361643164a9a632a4324271748063b87483a25343828672a372)) = box30328_30_gram320_run32 := by decide +kernel

private theorem box30328_30_gram320_run : box30328_30_gram316_right.bind (run row30328Orientation.signs 47 0x42a342634361643164a9a632a4324271748063b87483a25343828672a37280528732427182b67483a2538672a37287324231403143b882b686538253637265b086a0b410321082738073a853875361726072537032703170725071507230) = box30328_30_gram320_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x42a342634361643164a9a632a4324271748063b87483a25343828672a37280528732427182b67483a2538672a37287324231403143b882b686538253637265b086a0b410321082738073a853875361726072537032703170725071507230 box30328_30_gram320_run0_eq (box30328_30_gram320_run32_eq)

def box30328_30_gram320 : Tree 12 := .close 47 0x42a342634361643164a9a632a4324271748063b87483a25343828672a37280528732427182b67483a2538672a37287324231403143b882b686538253637265b086a0b410321082738073a853875361726072537032703170725071507230
private theorem box30328_30_gram320_checked : box30328_30_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram316_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram320_run (by decide +kernel)

def box30328_30_gram316 : Tree 12 := .split 9 0x43b8b370312031b7b0a5b052a05171502150 0 7 (91626854615041) box30328_30_gram317 box30328_30_gram320
private theorem box30328_30_gram316_checked : box30328_30_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram315_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram316_run box30328_30_gram316_left_eq box30328_30_gram316_right_eq box30328_30_gram317_checked box30328_30_gram320_checked

private def box30328_30_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram315_right.bind (run row30328Orientation.signs 26 0x63b8865363b886a08073a853875343b853b7637265b032a0b370a370b41031b7a0b5b0a5a6726072b052b271a051537072502150))).map Grid.toRows)
private def box30328_30_gram321_run0 : Option (Grid 12) := box30328_30_gram321_run0Rows.map Grid.ofRows
private theorem box30328_30_gram321_run0_eq : (box30328_30_gram315_right.bind (run row30328Orientation.signs 26 0x63b8865363b886a08073a853875343b853b7637265b032a0b370a370b41031b7a0b5b0a5a6726072b052b271a051537072502150)) = box30328_30_gram321_run0 := by decide +kernel

private theorem box30328_30_gram321_run : box30328_30_gram315_right.bind (run row30328Orientation.signs 26 0x63b8865363b886a08073a853875343b853b7637265b032a0b370a370b41031b7a0b5b0a5a6726072b052b271a051537072502150) = box30328_30_gram321_run0 :=
  box30328_30_gram321_run0_eq

private def box30328_30_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram321_run0 0 0 0 7 (91626854615041) false).map Grid.toRows)
private def box30328_30_gram321_left : Option (Grid 12) := box30328_30_gram321_leftRows.map Grid.ofRows
private theorem box30328_30_gram321_left_eq : splitChild? row30328Orientation.signs box30328_30_gram321_run0 0 0 0 7 (91626854615041) false = box30328_30_gram321_left := by decide +kernel

private def box30328_30_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram321_run0 0 0 0 7 (91626854615041) true).map Grid.toRows)
private def box30328_30_gram321_right : Option (Grid 12) := box30328_30_gram321_rightRows.map Grid.ofRows
private theorem box30328_30_gram321_right_eq : splitChild? row30328Orientation.signs box30328_30_gram321_run0 0 0 0 7 (91626854615041) true = box30328_30_gram321_right := by decide +kernel

private def box30328_30_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram321_left.bind (run row30328Orientation.signs 32 0x72a4726442a3426374a2a4324271746143616431748064a963b88672a43242714031748087307483a2534382a372805287324271403143b882b6807387538653a2538253a372637265324231a6b063703150b4107410321063b843b853b782b68653617260724031b37063705370317072507150))).map Grid.toRows)
private def box30328_30_gram322_run0 : Option (Grid 12) := box30328_30_gram322_run0Rows.map Grid.ofRows
private theorem box30328_30_gram322_run0_eq : (box30328_30_gram321_left.bind (run row30328Orientation.signs 32 0x72a4726442a3426374a2a4324271746143616431748064a963b88672a43242714031748087307483a2534382a372805287324271403143b882b6807387538653a2538253a372637265324231a6b063703150b4107410321063b843b853b782b68653617260724031b37063705370317072507150)) = box30328_30_gram322_run0 := by decide +kernel

private def box30328_30_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram322_run0.bind (run row30328Orientation.signs 26 0x72a4726442a3426374a2a4324271746143616431748064a963b88672a43242714031748087307483a2534382a372805287324271))).map Grid.toRows)
private def box30328_30_gram322_run32 : Option (Grid 12) := box30328_30_gram322_run32Rows.map Grid.ofRows
private theorem box30328_30_gram322_run32_eq : (box30328_30_gram322_run0.bind (run row30328Orientation.signs 26 0x72a4726442a3426374a2a4324271746143616431748064a963b88672a43242714031748087307483a2534382a372805287324271)) = box30328_30_gram322_run32 := by decide +kernel

private theorem box30328_30_gram322_run : box30328_30_gram321_left.bind (run row30328Orientation.signs 58 0x72a4726442a3426374a2a4324271746143616431748064a963b88672a43242714031748087307483a2534382a372805287324271403143b882b6807387538653a2538253a372637265324231a6b063703150b4107410321063b843b853b782b68653617260724031b37063705370317072507150) = box30328_30_gram322_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x72a4726442a3426374a2a4324271746143616431748064a963b88672a43242714031748087307483a2534382a372805287324271403143b882b6807387538653a2538253a372637265324231a6b063703150b4107410321063b843b853b782b68653617260724031b37063705370317072507150 box30328_30_gram322_run0_eq (box30328_30_gram322_run32_eq)

def box30328_30_gram322 : Tree 12 := .close 58 0x72a4726442a3426374a2a4324271746143616431748064a963b88672a43242714031748087307483a2534382a372805287324271403143b882b6807387538653a2538253a372637265324231a6b063703150b4107410321063b843b853b782b68653617260724031b37063705370317072507150
private theorem box30328_30_gram322_checked : box30328_30_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram321_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram322_run (by decide +kernel)

private def box30328_30_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram321_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram323_run0 : Option (Grid 12) := box30328_30_gram323_run0Rows.map Grid.ofRows
private theorem box30328_30_gram323_run0_eq : (box30328_30_gram321_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram323_run0 := by decide +kernel

private theorem box30328_30_gram323_run : box30328_30_gram321_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram323_run0 :=
  box30328_30_gram323_run0_eq

def box30328_30_gram323 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram323_checked : box30328_30_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram321_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram323_run (by decide +kernel)

def box30328_30_gram321 : Tree 12 := .split 26 0x63b8865363b886a08073a853875343b853b7637265b032a0b370a370b41031b7a0b5b0a5a6726072b052b271a051537072502150 0 7 (91626854615041) box30328_30_gram322 box30328_30_gram323
private theorem box30328_30_gram321_checked : box30328_30_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram315_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram321_run box30328_30_gram321_left_eq box30328_30_gram321_right_eq box30328_30_gram322_checked box30328_30_gram323_checked

def box30328_30_gram315 : Tree 12 := .split 14 0x72b571a5b3a0a37074b1a051a120a8b5a0b5ba75b052b27172507150 0 5 (125308936066736) box30328_30_gram316 box30328_30_gram321
private theorem box30328_30_gram315_checked : box30328_30_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram314_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram315_run box30328_30_gram315_left_eq box30328_30_gram315_right_eq box30328_30_gram316_checked box30328_30_gram321_checked

private def box30328_30_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram314_right.bind (run row30328Orientation.signs 17 0x74b1b3a0a37072b571a5a072b052a051a1b0b2a072a0a8b572b5a0b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_30_gram324_run0 : Option (Grid 12) := box30328_30_gram324_run0Rows.map Grid.ofRows
private theorem box30328_30_gram324_run0_eq : (box30328_30_gram314_right.bind (run row30328Orientation.signs 17 0x74b1b3a0a37072b571a5a072b052a051a1b0b2a072a0a8b572b5a0b5b2a5b0a5ba75)) = box30328_30_gram324_run0 := by decide +kernel

private theorem box30328_30_gram324_run : box30328_30_gram314_right.bind (run row30328Orientation.signs 17 0x74b1b3a0a37072b571a5a072b052a051a1b0b2a072a0a8b572b5a0b5b2a5b0a5ba75) = box30328_30_gram324_run0 :=
  box30328_30_gram324_run0_eq

private def box30328_30_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram324_run0 0 0 0 5 (125308936066736) false).map Grid.toRows)
private def box30328_30_gram324_left : Option (Grid 12) := box30328_30_gram324_leftRows.map Grid.ofRows
private theorem box30328_30_gram324_left_eq : splitChild? row30328Orientation.signs box30328_30_gram324_run0 0 0 0 5 (125308936066736) false = box30328_30_gram324_left := by decide +kernel

private def box30328_30_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram324_run0 0 0 0 5 (125308936066736) true).map Grid.toRows)
private def box30328_30_gram324_right : Option (Grid 12) := box30328_30_gram324_rightRows.map Grid.ofRows
private theorem box30328_30_gram324_right_eq : splitChild? row30328Orientation.signs box30328_30_gram324_run0 0 0 0 5 (125308936066736) true = box30328_30_gram324_right := by decide +kernel

private def box30328_30_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram324_left.bind (run row30328Orientation.signs 32 0x43a2a372436243614231315064a963b8726342638653a25343a253824382a37263726172a63285326532a43264324271748064a963b8658782767483807372638653a2538253a48253824382a3728052a8328732a6326532a432427163b86587827687657483a2538672a3728732653263b882b68653a2534231403163b843b8b41086baa8538253a3726372403182305320321043b853b78073875365b0b370317053b731b76072b071b3a0a370712031207210b052a0512150))).map Grid.toRows)
private def box30328_30_gram325_run0 : Option (Grid 12) := box30328_30_gram325_run0Rows.map Grid.ofRows
private theorem box30328_30_gram325_run0_eq : (box30328_30_gram324_left.bind (run row30328Orientation.signs 32 0x43a2a372436243614231315064a963b8726342638653a25343a253824382a37263726172a63285326532a43264324271748064a963b8658782767483807372638653a2538253a48253824382a3728052a8328732a6326532a432427163b86587827687657483a2538672a3728732653263b882b68653a2534231403163b843b8b41086baa8538253a3726372403182305320321043b853b78073875365b0b370317053b731b76072b071b3a0a370712031207210b052a0512150)) = box30328_30_gram325_run0 := by decide +kernel

private def box30328_30_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram325_run0.bind (run row30328Orientation.signs 32 0x43a2a372436243614231315064a963b8726342638653a25343a253824382a37263726172a63285326532a43264324271748064a963b8658782767483807372638653a2538253a48253824382a3728052a8328732a6326532a432427163b86587827687657483a2538672a3728732653263b882b68653a2534231))).map Grid.toRows)
private def box30328_30_gram325_run32 : Option (Grid 12) := box30328_30_gram325_run32Rows.map Grid.ofRows
private theorem box30328_30_gram325_run32_eq : (box30328_30_gram325_run0.bind (run row30328Orientation.signs 32 0x43a2a372436243614231315064a963b8726342638653a25343a253824382a37263726172a63285326532a43264324271748064a963b8658782767483807372638653a2538253a48253824382a3728052a8328732a6326532a432427163b86587827687657483a2538672a3728732653263b882b68653a2534231)) = box30328_30_gram325_run32 := by decide +kernel

private def box30328_30_gram325_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram325_run32.bind (run row30328Orientation.signs 29 0x43a2a372436243614231315064a963b8726342638653a25343a253824382a37263726172a63285326532a43264324271748064a963b865878276))).map Grid.toRows)
private def box30328_30_gram325_run64 : Option (Grid 12) := box30328_30_gram325_run64Rows.map Grid.ofRows
private theorem box30328_30_gram325_run64_eq : (box30328_30_gram325_run32.bind (run row30328Orientation.signs 29 0x43a2a372436243614231315064a963b8726342638653a25343a253824382a37263726172a63285326532a43264324271748064a963b865878276)) = box30328_30_gram325_run64 := by decide +kernel

private theorem box30328_30_gram325_run : box30328_30_gram324_left.bind (run row30328Orientation.signs 93 0x43a2a372436243614231315064a963b8726342638653a25343a253824382a37263726172a63285326532a43264324271748064a963b8658782767483807372638653a2538253a48253824382a3728052a8328732a6326532a432427163b86587827687657483a2538672a3728732653263b882b68653a2534231403163b843b8b41086baa8538253a3726372403182305320321043b853b78073875365b0b370317053b731b76072b071b3a0a370712031207210b052a0512150) = box30328_30_gram325_run64 :=
  run_from_eq row30328Orientation.signs 32 61 0x43a2a372436243614231315064a963b8726342638653a25343a253824382a37263726172a63285326532a43264324271748064a963b8658782767483807372638653a2538253a48253824382a3728052a8328732a6326532a432427163b86587827687657483a2538672a3728732653263b882b68653a2534231403163b843b8b41086baa8538253a3726372403182305320321043b853b78073875365b0b370317053b731b76072b071b3a0a370712031207210b052a0512150 box30328_30_gram325_run0_eq (run_from_eq row30328Orientation.signs 32 29 0x43a2a372436243614231315064a963b8726342638653a25343a253824382a37263726172a63285326532a43264324271748064a963b8658782767483807372638653a2538253a48253824382a3728052a8328732a6326532a432427163b86587827687657483a2538672a3728732653263b882b68653a2534231 box30328_30_gram325_run32_eq (box30328_30_gram325_run64_eq))

def box30328_30_gram325 : Tree 12 := .close 93 0x43a2a372436243614231315064a963b8726342638653a25343a253824382a37263726172a63285326532a43264324271748064a963b8658782767483807372638653a2538253a48253824382a3728052a8328732a6326532a432427163b86587827687657483a2538672a3728732653263b882b68653a2534231403163b843b8b41086baa8538253a3726372403182305320321043b853b78073875365b0b370317053b731b76072b071b3a0a370712031207210b052a0512150
private theorem box30328_30_gram325_checked : box30328_30_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram324_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram325_run (by decide +kernel)

private def box30328_30_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram324_right.bind (run row30328Orientation.signs 15 0x8073875365b043b853b731b76072b370712031207210b0a5b052a0512150))).map Grid.toRows)
private def box30328_30_gram326_run0 : Option (Grid 12) := box30328_30_gram326_run0Rows.map Grid.ofRows
private theorem box30328_30_gram326_run0_eq : (box30328_30_gram324_right.bind (run row30328Orientation.signs 15 0x8073875365b043b853b731b76072b370712031207210b0a5b052a0512150)) = box30328_30_gram326_run0 := by decide +kernel

private theorem box30328_30_gram326_run : box30328_30_gram324_right.bind (run row30328Orientation.signs 15 0x8073875365b043b853b731b76072b370712031207210b0a5b052a0512150) = box30328_30_gram326_run0 :=
  box30328_30_gram326_run0_eq

private def box30328_30_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram326_run0 0 0 0 7 (91626854615041) false).map Grid.toRows)
private def box30328_30_gram326_left : Option (Grid 12) := box30328_30_gram326_leftRows.map Grid.ofRows
private theorem box30328_30_gram326_left_eq : splitChild? row30328Orientation.signs box30328_30_gram326_run0 0 0 0 7 (91626854615041) false = box30328_30_gram326_left := by decide +kernel

private def box30328_30_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram326_run0 0 0 0 7 (91626854615041) true).map Grid.toRows)
private def box30328_30_gram326_right : Option (Grid 12) := box30328_30_gram326_rightRows.map Grid.ofRows
private theorem box30328_30_gram326_right_eq : splitChild? row30328Orientation.signs box30328_30_gram326_run0 0 0 0 7 (91626854615041) true = box30328_30_gram326_right := by decide +kernel

private def box30328_30_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram326_left.bind (run row30328Orientation.signs 32 0x6341315064a963856583865343a2a48253824382a37263726172a832a6327632853265324271748063b8827674838073a853a2538672a372876280528732403143b853b782b68653a2538253a372637265b086a0b3708230b4105310321053b7a853a672a372a0726072b071b3703270317071207210))).map Grid.toRows)
private def box30328_30_gram327_run0 : Option (Grid 12) := box30328_30_gram327_run0Rows.map Grid.ofRows
private theorem box30328_30_gram327_run0_eq : (box30328_30_gram326_left.bind (run row30328Orientation.signs 32 0x6341315064a963856583865343a2a48253824382a37263726172a832a6327632853265324271748063b8827674838073a853a2538672a372876280528732403143b853b782b68653a2538253a372637265b086a0b3708230b4105310321053b7a853a672a372a0726072b071b3703270317071207210)) = box30328_30_gram327_run0 := by decide +kernel

private def box30328_30_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram327_run0.bind (run row30328Orientation.signs 27 0x6341315064a963856583865343a2a48253824382a37263726172a832a6327632853265324271748063b8827674838073a853a2538672))).map Grid.toRows)
private def box30328_30_gram327_run32 : Option (Grid 12) := box30328_30_gram327_run32Rows.map Grid.ofRows
private theorem box30328_30_gram327_run32_eq : (box30328_30_gram327_run0.bind (run row30328Orientation.signs 27 0x6341315064a963856583865343a2a48253824382a37263726172a832a6327632853265324271748063b8827674838073a853a2538672)) = box30328_30_gram327_run32 := by decide +kernel

private theorem box30328_30_gram327_run : box30328_30_gram326_left.bind (run row30328Orientation.signs 59 0x6341315064a963856583865343a2a48253824382a37263726172a832a6327632853265324271748063b8827674838073a853a2538672a372876280528732403143b853b782b68653a2538253a372637265b086a0b3708230b4105310321053b7a853a672a372a0726072b071b3703270317071207210) = box30328_30_gram327_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x6341315064a963856583865343a2a48253824382a37263726172a832a6327632853265324271748063b8827674838073a853a2538672a372876280528732403143b853b782b68653a2538253a372637265b086a0b3708230b4105310321053b7a853a672a372a0726072b071b3703270317071207210 box30328_30_gram327_run0_eq (box30328_30_gram327_run32_eq)

def box30328_30_gram327 : Tree 12 := .close 59 0x6341315064a963856583865343a2a48253824382a37263726172a832a6327632853265324271748063b8827674838073a853a2538672a372876280528732403143b853b782b68653a2538253a372637265b086a0b3708230b4105310321053b7a853a672a372a0726072b071b3703270317071207210
private theorem box30328_30_gram327_checked : box30328_30_gram327.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram326_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram327_run (by decide +kernel)

private def box30328_30_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram326_right.bind (run row30328Orientation.signs 32 0x63413150612064a963856073865343a253826052a632763285326532a43242717480873063b865878276876580738653a25382535382438280528732853265324271403163b843b86587827674838672a3728762873282b68653a2536572a372b41063b886738753a2538253a3726372823071305310321053b742314031b37032703170))).map Grid.toRows)
private def box30328_30_gram328_run0 : Option (Grid 12) := box30328_30_gram328_run0Rows.map Grid.ofRows
private theorem box30328_30_gram328_run0_eq : (box30328_30_gram326_right.bind (run row30328Orientation.signs 32 0x63413150612064a963856073865343a253826052a632763285326532a43242717480873063b865878276876580738653a25382535382438280528732853265324271403163b843b86587827674838672a3728762873282b68653a2536572a372b41063b886738753a2538253a3726372823071305310321053b742314031b37032703170)) = box30328_30_gram328_run0 := by decide +kernel

private def box30328_30_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram328_run0.bind (run row30328Orientation.signs 32 0x63413150612064a963856073865343a253826052a632763285326532a43242717480873063b865878276876580738653a253825353824382805287328532653242714031))).map Grid.toRows)
private def box30328_30_gram328_run32 : Option (Grid 12) := box30328_30_gram328_run32Rows.map Grid.ofRows
private theorem box30328_30_gram328_run32_eq : (box30328_30_gram328_run0.bind (run row30328Orientation.signs 32 0x63413150612064a963856073865343a253826052a632763285326532a43242717480873063b865878276876580738653a253825353824382805287328532653242714031)) = box30328_30_gram328_run32 := by decide +kernel

private def box30328_30_gram328_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram328_run32.bind (run row30328Orientation.signs 2 0x63413150))).map Grid.toRows)
private def box30328_30_gram328_run64 : Option (Grid 12) := box30328_30_gram328_run64Rows.map Grid.ofRows
private theorem box30328_30_gram328_run64_eq : (box30328_30_gram328_run32.bind (run row30328Orientation.signs 2 0x63413150)) = box30328_30_gram328_run64 := by decide +kernel

private theorem box30328_30_gram328_run : box30328_30_gram326_right.bind (run row30328Orientation.signs 66 0x63413150612064a963856073865343a253826052a632763285326532a43242717480873063b865878276876580738653a25382535382438280528732853265324271403163b843b86587827674838672a3728762873282b68653a2536572a372b41063b886738753a2538253a3726372823071305310321053b742314031b37032703170) = box30328_30_gram328_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x63413150612064a963856073865343a253826052a632763285326532a43242717480873063b865878276876580738653a25382535382438280528732853265324271403163b843b86587827674838672a3728762873282b68653a2536572a372b41063b886738753a2538253a3726372823071305310321053b742314031b37032703170 box30328_30_gram328_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x63413150612064a963856073865343a253826052a632763285326532a43242717480873063b865878276876580738653a253825353824382805287328532653242714031 box30328_30_gram328_run32_eq (box30328_30_gram328_run64_eq))

def box30328_30_gram328 : Tree 12 := .close 66 0x63413150612064a963856073865343a253826052a632763285326532a43242717480873063b865878276876580738653a25382535382438280528732853265324271403163b843b86587827674838672a3728762873282b68653a2536572a372b41063b886738753a2538253a3726372823071305310321053b742314031b37032703170
private theorem box30328_30_gram328_checked : box30328_30_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram326_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram328_run (by decide +kernel)

def box30328_30_gram326 : Tree 12 := .split 15 0x8073875365b043b853b731b76072b370712031207210b0a5b052a0512150 0 7 (91626854615041) box30328_30_gram327 box30328_30_gram328
private theorem box30328_30_gram326_checked : box30328_30_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram324_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram326_run box30328_30_gram326_left_eq box30328_30_gram326_right_eq box30328_30_gram327_checked box30328_30_gram328_checked

def box30328_30_gram324 : Tree 12 := .split 17 0x74b1b3a0a37072b571a5a072b052a051a1b0b2a072a0a8b572b5a0b5b2a5b0a5ba75 0 5 (125308936066736) box30328_30_gram325 box30328_30_gram326
private theorem box30328_30_gram324_checked : box30328_30_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram314_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram324_run box30328_30_gram324_left_eq box30328_30_gram324_right_eq box30328_30_gram325_checked box30328_30_gram326_checked

def box30328_30_gram314 : Tree 12 := .split 0 0x0 5 7 (-199598293162056) box30328_30_gram315 box30328_30_gram324
theorem box30328_30_gram314_checked : box30328_30_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram304_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram314_run box30328_30_gram314_left_eq box30328_30_gram314_right_eq box30328_30_gram315_checked box30328_30_gram324_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
