module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_19_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram142_right.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_19_gram180_run0 : Option (Grid 12) := box30328_19_gram180_run0Rows.map Grid.ofRows
private theorem box30328_19_gram180_run0_eq : (box30328_19_gram142_right.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_19_gram180_run0 := by decide +kernel

private theorem box30328_19_gram180_run : box30328_19_gram142_right.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_19_gram180_run0 :=
  box30328_19_gram180_run0_eq

private def box30328_19_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram180_run0 0 0 0 7 (92719166090920) false).map Grid.toRows)
private def box30328_19_gram180_left : Option (Grid 12) := box30328_19_gram180_leftRows.map Grid.ofRows
private theorem box30328_19_gram180_left_eq : splitChild? row30328Orientation.signs box30328_19_gram180_run0 0 0 0 7 (92719166090920) false = box30328_19_gram180_left := by decide +kernel

private def box30328_19_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram180_run0 0 0 0 7 (92719166090920) true).map Grid.toRows)
private def box30328_19_gram180_right : Option (Grid 12) := box30328_19_gram180_rightRows.map Grid.ofRows
private theorem box30328_19_gram180_right_eq : splitChild? row30328Orientation.signs box30328_19_gram180_run0 0 0 0 7 (92719166090920) true = box30328_19_gram180_right := by decide +kernel

private theorem box30328_19_gram181_run : box30328_19_gram180_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram180_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram180_left

private def box30328_19_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram180_left 0 0 5 7 (-186226320703543) false).map Grid.toRows)
private def box30328_19_gram181_left : Option (Grid 12) := box30328_19_gram181_leftRows.map Grid.ofRows
private theorem box30328_19_gram181_left_eq : splitChild? row30328Orientation.signs box30328_19_gram180_left 0 0 5 7 (-186226320703543) false = box30328_19_gram181_left := by decide +kernel

private def box30328_19_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram180_left 0 0 5 7 (-186226320703543) true).map Grid.toRows)
private def box30328_19_gram181_right : Option (Grid 12) := box30328_19_gram181_rightRows.map Grid.ofRows
private theorem box30328_19_gram181_right_eq : splitChild? row30328Orientation.signs box30328_19_gram180_left 0 0 5 7 (-186226320703543) true = box30328_19_gram181_right := by decide +kernel

private def box30328_19_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram181_left.bind (run row30328Orientation.signs 16 0x637232a0a37072b571a5a051a1b0b2a0a0b5b052a051a8b5a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_19_gram182_run0 : Option (Grid 12) := box30328_19_gram182_run0Rows.map Grid.ofRows
private theorem box30328_19_gram182_run0_eq : (box30328_19_gram181_left.bind (run row30328Orientation.signs 16 0x637232a0a37072b571a5a051a1b0b2a0a0b5b052a051a8b5a1b5b2a5b0a5ba75)) = box30328_19_gram182_run0 := by decide +kernel

private theorem box30328_19_gram182_run : box30328_19_gram181_left.bind (run row30328Orientation.signs 16 0x637232a0a37072b571a5a051a1b0b2a0a0b5b052a051a8b5a1b5b2a5b0a5ba75) = box30328_19_gram182_run0 :=
  box30328_19_gram182_run0_eq

private def box30328_19_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram182_run0 0 0 0 5 (150100704149380) false).map Grid.toRows)
private def box30328_19_gram182_left : Option (Grid 12) := box30328_19_gram182_leftRows.map Grid.ofRows
private theorem box30328_19_gram182_left_eq : splitChild? row30328Orientation.signs box30328_19_gram182_run0 0 0 0 5 (150100704149380) false = box30328_19_gram182_left := by decide +kernel

private def box30328_19_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram182_run0 0 0 0 5 (150100704149380) true).map Grid.toRows)
private def box30328_19_gram182_right : Option (Grid 12) := box30328_19_gram182_rightRows.map Grid.ofRows
private theorem box30328_19_gram182_right_eq : splitChild? row30328Orientation.signs box30328_19_gram182_run0 0 0 0 5 (150100704149380) true = box30328_19_gram182_right := by decide +kernel

private def box30328_19_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram182_left.bind (run row30328Orientation.signs 9 0x31b771b0b3a0a370a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_19_gram183_run0 : Option (Grid 12) := box30328_19_gram183_run0Rows.map Grid.ofRows
private theorem box30328_19_gram183_run0_eq : (box30328_19_gram182_left.bind (run row30328Orientation.signs 9 0x31b771b0b3a0a370a0b5b0a5b052a0512150)) = box30328_19_gram183_run0 := by decide +kernel

private theorem box30328_19_gram183_run : box30328_19_gram182_left.bind (run row30328Orientation.signs 9 0x31b771b0b3a0a370a0b5b0a5b052a0512150) = box30328_19_gram183_run0 :=
  box30328_19_gram183_run0_eq

private def box30328_19_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram183_run0 0 0 0 7 (81242858479228) false).map Grid.toRows)
private def box30328_19_gram183_left : Option (Grid 12) := box30328_19_gram183_leftRows.map Grid.ofRows
private theorem box30328_19_gram183_left_eq : splitChild? row30328Orientation.signs box30328_19_gram183_run0 0 0 0 7 (81242858479228) false = box30328_19_gram183_left := by decide +kernel

private def box30328_19_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram183_run0 0 0 0 7 (81242858479228) true).map Grid.toRows)
private def box30328_19_gram183_right : Option (Grid 12) := box30328_19_gram183_rightRows.map Grid.ofRows
private theorem box30328_19_gram183_right_eq : splitChild? row30328Orientation.signs box30328_19_gram183_run0 0 0 0 7 (81242858479228) true = box30328_19_gram183_right := by decide +kernel

private def box30328_19_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram183_left.bind (run row30328Orientation.signs 32 0x61a99184987291726172873297a072a0813082b680b68653825390a292a6867382738753a253a672a3726372a6b065b0a1b05310321053b7a0b5b0a565b26072b27172a0ba70b3703170))).map Grid.toRows)
private def box30328_19_gram184_run0 : Option (Grid 12) := box30328_19_gram184_run0Rows.map Grid.ofRows
private theorem box30328_19_gram184_run0_eq : (box30328_19_gram183_left.bind (run row30328Orientation.signs 32 0x61a99184987291726172873297a072a0813082b680b68653825390a292a6867382738753a253a672a3726372a6b065b0a1b05310321053b7a0b5b0a565b26072b27172a0ba70b3703170)) = box30328_19_gram184_run0 := by decide +kernel

private def box30328_19_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram184_run0.bind (run row30328Orientation.signs 5 0x61a99184987291726172))).map Grid.toRows)
private def box30328_19_gram184_run32 : Option (Grid 12) := box30328_19_gram184_run32Rows.map Grid.ofRows
private theorem box30328_19_gram184_run32_eq : (box30328_19_gram184_run0.bind (run row30328Orientation.signs 5 0x61a99184987291726172)) = box30328_19_gram184_run32 := by decide +kernel

private theorem box30328_19_gram184_run : box30328_19_gram183_left.bind (run row30328Orientation.signs 37 0x61a99184987291726172873297a072a0813082b680b68653825390a292a6867382738753a253a672a3726372a6b065b0a1b05310321053b7a0b5b0a565b26072b27172a0ba70b3703170) = box30328_19_gram184_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x61a99184987291726172873297a072a0813082b680b68653825390a292a6867382738753a253a672a3726372a6b065b0a1b05310321053b7a0b5b0a565b26072b27172a0ba70b3703170 box30328_19_gram184_run0_eq (box30328_19_gram184_run32_eq)

def box30328_19_gram184 : Tree 12 := .close 37 0x61a99184987291726172873297a072a0813082b680b68653825390a292a6867382738753a253a672a3726372a6b065b0a1b05310321053b7a0b5b0a565b26072b27172a0ba70b3703170
private theorem box30328_19_gram184_checked : box30328_19_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram183_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram184_run (by decide +kernel)

private def box30328_19_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram183_right.bind (run row30328Orientation.signs 15 0x63b8a6b086a0a672607272a08073a85387535310321053b7b370a3703170))).map Grid.toRows)
private def box30328_19_gram185_run0 : Option (Grid 12) := box30328_19_gram185_run0Rows.map Grid.ofRows
private theorem box30328_19_gram185_run0_eq : (box30328_19_gram183_right.bind (run row30328Orientation.signs 15 0x63b8a6b086a0a672607272a08073a85387535310321053b7b370a3703170)) = box30328_19_gram185_run0 := by decide +kernel

private theorem box30328_19_gram185_run : box30328_19_gram183_right.bind (run row30328Orientation.signs 15 0x63b8a6b086a0a672607272a08073a85387535310321053b7b370a3703170) = box30328_19_gram185_run0 :=
  box30328_19_gram185_run0_eq

private def box30328_19_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram185_run0 0 0 5 7 (-196854281455692) false).map Grid.toRows)
private def box30328_19_gram185_left : Option (Grid 12) := box30328_19_gram185_leftRows.map Grid.ofRows
private theorem box30328_19_gram185_left_eq : splitChild? row30328Orientation.signs box30328_19_gram185_run0 0 0 5 7 (-196854281455692) false = box30328_19_gram185_left := by decide +kernel

private def box30328_19_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram185_run0 0 0 5 7 (-196854281455692) true).map Grid.toRows)
private def box30328_19_gram185_right : Option (Grid 12) := box30328_19_gram185_rightRows.map Grid.ofRows
private theorem box30328_19_gram185_right_eq : splitChild? row30328Orientation.signs box30328_19_gram185_run0 0 0 5 7 (-196854281455692) true = box30328_19_gram185_right := by decide +kernel

private def box30328_19_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram185_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram186_run0 : Option (Grid 12) := box30328_19_gram186_run0Rows.map Grid.ofRows
private theorem box30328_19_gram186_run0_eq : (box30328_19_gram185_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram186_run0 := by decide +kernel

private theorem box30328_19_gram186_run : box30328_19_gram185_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram186_run0 :=
  box30328_19_gram186_run0_eq

def box30328_19_gram186 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram186_checked : box30328_19_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram185_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram186_run (by decide +kernel)

private def box30328_19_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram185_right.bind (run row30328Orientation.signs 22 0x7063605263856583637265325310321063b88653637265b086a065a0317072b5a0b571a5b0a5ba7580738753))).map Grid.toRows)
private def box30328_19_gram187_run0 : Option (Grid 12) := box30328_19_gram187_run0Rows.map Grid.ofRows
private theorem box30328_19_gram187_run0_eq : (box30328_19_gram185_right.bind (run row30328Orientation.signs 22 0x7063605263856583637265325310321063b88653637265b086a065a0317072b5a0b571a5b0a5ba7580738753)) = box30328_19_gram187_run0 := by decide +kernel

private theorem box30328_19_gram187_run : box30328_19_gram185_right.bind (run row30328Orientation.signs 22 0x7063605263856583637265325310321063b88653637265b086a065a0317072b5a0b571a5b0a5ba7580738753) = box30328_19_gram187_run0 :=
  box30328_19_gram187_run0_eq

def box30328_19_gram187 : Tree 12 := .close 22 0x7063605263856583637265325310321063b88653637265b086a065a0317072b5a0b571a5b0a5ba7580738753
private theorem box30328_19_gram187_checked : box30328_19_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram185_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram187_run (by decide +kernel)

def box30328_19_gram185 : Tree 12 := .split 15 0x63b8a6b086a0a672607272a08073a85387535310321053b7b370a3703170 5 7 (-196854281455692) box30328_19_gram186 box30328_19_gram187
private theorem box30328_19_gram185_checked : box30328_19_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram183_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram185_run box30328_19_gram185_left_eq box30328_19_gram185_right_eq box30328_19_gram186_checked box30328_19_gram187_checked

def box30328_19_gram183 : Tree 12 := .split 9 0x31b771b0b3a0a370a0b5b0a5b052a0512150 0 7 (81242858479228) box30328_19_gram184 box30328_19_gram185
private theorem box30328_19_gram183_checked : box30328_19_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram182_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram183_run box30328_19_gram183_left_eq box30328_19_gram183_right_eq box30328_19_gram184_checked box30328_19_gram185_checked

private def box30328_19_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram182_right.bind (run row30328Orientation.signs 8 0xb3a0a3704210a0b5b0a5b05240512150))).map Grid.toRows)
private def box30328_19_gram188_run0 : Option (Grid 12) := box30328_19_gram188_run0Rows.map Grid.ofRows
private theorem box30328_19_gram188_run0_eq : (box30328_19_gram182_right.bind (run row30328Orientation.signs 8 0xb3a0a3704210a0b5b0a5b05240512150)) = box30328_19_gram188_run0 := by decide +kernel

private theorem box30328_19_gram188_run : box30328_19_gram182_right.bind (run row30328Orientation.signs 8 0xb3a0a3704210a0b5b0a5b05240512150) = box30328_19_gram188_run0 :=
  box30328_19_gram188_run0_eq

private def box30328_19_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram188_run0 0 0 0 7 (81242858479228) false).map Grid.toRows)
private def box30328_19_gram188_left : Option (Grid 12) := box30328_19_gram188_leftRows.map Grid.ofRows
private theorem box30328_19_gram188_left_eq : splitChild? row30328Orientation.signs box30328_19_gram188_run0 0 0 0 7 (81242858479228) false = box30328_19_gram188_left := by decide +kernel

private def box30328_19_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram188_run0 0 0 0 7 (81242858479228) true).map Grid.toRows)
private def box30328_19_gram188_right : Option (Grid 12) := box30328_19_gram188_rightRows.map Grid.ofRows
private theorem box30328_19_gram188_right_eq : splitChild? row30328Orientation.signs box30328_19_gram188_run0 0 0 0 7 (81242858479228) true = box30328_19_gram188_right := by decide +kernel

private def box30328_19_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram188_left.bind (run row30328Orientation.signs 32 0x61949184987291726471746174808730813064a97483a4828052a83287324231317043b882b68653a253825397a2a37265b074b071b072a063b853b792a64296b0a5867382738073a8538753a253b052a051a6b0a1b0b2a0ba70b370a37063705310321053b792a6a0b5b0a587b361726072b052a051b2a072a0ba70b370317031b7a0b5b0a565b2a672a172b052b271a051a1b071b072a0b370))).map Grid.toRows)
private def box30328_19_gram189_run0 : Option (Grid 12) := box30328_19_gram189_run0Rows.map Grid.ofRows
private theorem box30328_19_gram189_run0_eq : (box30328_19_gram188_left.bind (run row30328Orientation.signs 32 0x61949184987291726471746174808730813064a97483a4828052a83287324231317043b882b68653a253825397a2a37265b074b071b072a063b853b792a64296b0a5867382738073a8538753a253b052a051a6b0a1b0b2a0ba70b370a37063705310321053b792a6a0b5b0a587b361726072b052a051b2a072a0ba70b370317031b7a0b5b0a565b2a672a172b052b271a051a1b071b072a0b370)) = box30328_19_gram189_run0 := by decide +kernel

private def box30328_19_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram189_run0.bind (run row30328Orientation.signs 32 0x61949184987291726471746174808730813064a97483a4828052a83287324231317043b882b68653a253825397a2a37265b074b071b072a063b853b792a64296b0a5867382738073a8538753a253b052a051a6b0a1b0b2a0ba70))).map Grid.toRows)
private def box30328_19_gram189_run32 : Option (Grid 12) := box30328_19_gram189_run32Rows.map Grid.ofRows
private theorem box30328_19_gram189_run32_eq : (box30328_19_gram189_run0.bind (run row30328Orientation.signs 32 0x61949184987291726471746174808730813064a97483a4828052a83287324231317043b882b68653a253825397a2a37265b074b071b072a063b853b792a64296b0a5867382738073a8538753a253b052a051a6b0a1b0b2a0ba70)) = box30328_19_gram189_run32 := by decide +kernel

private def box30328_19_gram189_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram189_run32.bind (run row30328Orientation.signs 13 0x61949184987291726471746174808730813064a97483a4828052))).map Grid.toRows)
private def box30328_19_gram189_run64 : Option (Grid 12) := box30328_19_gram189_run64Rows.map Grid.ofRows
private theorem box30328_19_gram189_run64_eq : (box30328_19_gram189_run32.bind (run row30328Orientation.signs 13 0x61949184987291726471746174808730813064a97483a4828052)) = box30328_19_gram189_run64 := by decide +kernel

private theorem box30328_19_gram189_run : box30328_19_gram188_left.bind (run row30328Orientation.signs 77 0x61949184987291726471746174808730813064a97483a4828052a83287324231317043b882b68653a253825397a2a37265b074b071b072a063b853b792a64296b0a5867382738073a8538753a253b052a051a6b0a1b0b2a0ba70b370a37063705310321053b792a6a0b5b0a587b361726072b052a051b2a072a0ba70b370317031b7a0b5b0a565b2a672a172b052b271a051a1b071b072a0b370) = box30328_19_gram189_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x61949184987291726471746174808730813064a97483a4828052a83287324231317043b882b68653a253825397a2a37265b074b071b072a063b853b792a64296b0a5867382738073a8538753a253b052a051a6b0a1b0b2a0ba70b370a37063705310321053b792a6a0b5b0a587b361726072b052a051b2a072a0ba70b370317031b7a0b5b0a565b2a672a172b052b271a051a1b071b072a0b370 box30328_19_gram189_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x61949184987291726471746174808730813064a97483a4828052a83287324231317043b882b68653a253825397a2a37265b074b071b072a063b853b792a64296b0a5867382738073a8538753a253b052a051a6b0a1b0b2a0ba70 box30328_19_gram189_run32_eq (box30328_19_gram189_run64_eq))

def box30328_19_gram189 : Tree 12 := .close 77 0x61949184987291726471746174808730813064a97483a4828052a83287324231317043b882b68653a253825397a2a37265b074b071b072a063b853b792a64296b0a5867382738073a8538753a253b052a051a6b0a1b0b2a0ba70b370a37063705310321053b792a6a0b5b0a587b361726072b052a051b2a072a0ba70b370317031b7a0b5b0a565b2a672a172b052b271a051a1b071b072a0b370
private theorem box30328_19_gram189_checked : box30328_19_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram188_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram189_run (by decide +kernel)

private def box30328_19_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram188_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram190_run0 : Option (Grid 12) := box30328_19_gram190_run0Rows.map Grid.ofRows
private theorem box30328_19_gram190_run0_eq : (box30328_19_gram188_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram190_run0 := by decide +kernel

private theorem box30328_19_gram190_run : box30328_19_gram188_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram190_run0 :=
  box30328_19_gram190_run0_eq

def box30328_19_gram190 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram190_checked : box30328_19_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram188_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram190_run (by decide +kernel)

def box30328_19_gram188 : Tree 12 := .split 8 0xb3a0a3704210a0b5b0a5b05240512150 0 7 (81242858479228) box30328_19_gram189 box30328_19_gram190
private theorem box30328_19_gram188_checked : box30328_19_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram182_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram188_run box30328_19_gram188_left_eq box30328_19_gram188_right_eq box30328_19_gram189_checked box30328_19_gram190_checked

def box30328_19_gram182 : Tree 12 := .split 16 0x637232a0a37072b571a5a051a1b0b2a0a0b5b052a051a8b5a1b5b2a5b0a5ba75 0 5 (150100704149380) box30328_19_gram183 box30328_19_gram188
private theorem box30328_19_gram182_checked : box30328_19_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram181_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram182_run box30328_19_gram182_left_eq box30328_19_gram182_right_eq box30328_19_gram183_checked box30328_19_gram188_checked

private def box30328_19_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram181_right.bind (run row30328Orientation.signs 32 0xa8b753b78753a372b3705310b3a032a0317031b7a3726072b071a051a6b0a1b071b0b3a072a032a0a672a372a0726072b052b271b071a051a1b071b072a032a0a37072b571a5a172a072b052b271b071a051a1b071b0712072b571a5b0a5b052a051a1b0b2a072a0b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram191_run0 : Option (Grid 12) := box30328_19_gram191_run0Rows.map Grid.ofRows
private theorem box30328_19_gram191_run0_eq : (box30328_19_gram181_right.bind (run row30328Orientation.signs 32 0xa8b753b78753a372b3705310b3a032a0317031b7a3726072b071a051a6b0a1b071b0b3a072a032a0a672a372a0726072b052b271b071a051a1b071b072a032a0a37072b571a5a172a072b052b271b071a051a1b071b0712072b571a5b0a5b052a051a1b0b2a072a0b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75)) = box30328_19_gram191_run0 := by decide +kernel

private def box30328_19_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram191_run0.bind (run row30328Orientation.signs 30 0xa8b753b78753a372b3705310b3a032a0317031b7a3726072b071a051a6b0a1b071b0b3a072a032a0a672a372a0726072b052b271b071a051a1b071b0))).map Grid.toRows)
private def box30328_19_gram191_run32 : Option (Grid 12) := box30328_19_gram191_run32Rows.map Grid.ofRows
private theorem box30328_19_gram191_run32_eq : (box30328_19_gram191_run0.bind (run row30328Orientation.signs 30 0xa8b753b78753a372b3705310b3a032a0317031b7a3726072b071a051a6b0a1b071b0b3a072a032a0a672a372a0726072b052b271b071a051a1b071b0)) = box30328_19_gram191_run32 := by decide +kernel

private theorem box30328_19_gram191_run : box30328_19_gram181_right.bind (run row30328Orientation.signs 62 0xa8b753b78753a372b3705310b3a032a0317031b7a3726072b071a051a6b0a1b071b0b3a072a032a0a672a372a0726072b052b271b071a051a1b071b072a032a0a37072b571a5a172a072b052b271b071a051a1b071b0712072b571a5b0a5b052a051a1b0b2a072a0b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75) = box30328_19_gram191_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0xa8b753b78753a372b3705310b3a032a0317031b7a3726072b071a051a6b0a1b071b0b3a072a032a0a672a372a0726072b052b271b071a051a1b071b072a032a0a37072b571a5a172a072b052b271b071a051a1b071b0712072b571a5b0a5b052a051a1b0b2a072a0b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75 box30328_19_gram191_run0_eq (box30328_19_gram191_run32_eq)

private def box30328_19_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram191_run32 0 0 0 5 (150100704149380) false).map Grid.toRows)
private def box30328_19_gram191_left : Option (Grid 12) := box30328_19_gram191_leftRows.map Grid.ofRows
private theorem box30328_19_gram191_left_eq : splitChild? row30328Orientation.signs box30328_19_gram191_run32 0 0 0 5 (150100704149380) false = box30328_19_gram191_left := by decide +kernel

private def box30328_19_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram191_run32 0 0 0 5 (150100704149380) true).map Grid.toRows)
private def box30328_19_gram191_right : Option (Grid 12) := box30328_19_gram191_rightRows.map Grid.ofRows
private theorem box30328_19_gram191_right_eq : splitChild? row30328Orientation.signs box30328_19_gram191_run32 0 0 0 5 (150100704149380) true = box30328_19_gram191_right := by decide +kernel

private def box30328_19_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram191_left.bind (run row30328Orientation.signs 32 0x6187819498729172817261728762873271b097a082b692a68653825390a26372a6b065b086a072a05310321063b831b792a682a380a3867382738073a853a672a3726372a0726072b071a6b071b072a0ba70b370a270b1703210a8b731b78765b052a05165b065a02150))).map Grid.toRows)
private def box30328_19_gram192_run0 : Option (Grid 12) := box30328_19_gram192_run0Rows.map Grid.ofRows
private theorem box30328_19_gram192_run0_eq : (box30328_19_gram191_left.bind (run row30328Orientation.signs 32 0x6187819498729172817261728762873271b097a082b692a68653825390a26372a6b065b086a072a05310321063b831b792a682a380a3867382738073a853a672a3726372a0726072b071a6b071b072a0ba70b370a270b1703210a8b731b78765b052a05165b065a02150)) = box30328_19_gram192_run0 := by decide +kernel

private def box30328_19_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram192_run0.bind (run row30328Orientation.signs 21 0x6187819498729172817261728762873271b097a082b692a68653825390a26372a6b065b086a072a05310))).map Grid.toRows)
private def box30328_19_gram192_run32 : Option (Grid 12) := box30328_19_gram192_run32Rows.map Grid.ofRows
private theorem box30328_19_gram192_run32_eq : (box30328_19_gram192_run0.bind (run row30328Orientation.signs 21 0x6187819498729172817261728762873271b097a082b692a68653825390a26372a6b065b086a072a05310)) = box30328_19_gram192_run32 := by decide +kernel

private theorem box30328_19_gram192_run : box30328_19_gram191_left.bind (run row30328Orientation.signs 53 0x6187819498729172817261728762873271b097a082b692a68653825390a26372a6b065b086a072a05310321063b831b792a682a380a3867382738073a853a672a3726372a0726072b071a6b071b072a0ba70b370a270b1703210a8b731b78765b052a05165b065a02150) = box30328_19_gram192_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x6187819498729172817261728762873271b097a082b692a68653825390a26372a6b065b086a072a05310321063b831b792a682a380a3867382738073a853a672a3726372a0726072b071a6b071b072a0ba70b370a270b1703210a8b731b78765b052a05165b065a02150 box30328_19_gram192_run0_eq (box30328_19_gram192_run32_eq)

def box30328_19_gram192 : Tree 12 := .close 53 0x6187819498729172817261728762873271b097a082b692a68653825390a26372a6b065b086a072a05310321063b831b792a682a380a3867382738073a853a672a3726372a0726072b071a6b071b072a0ba70b370a270b1703210a8b731b78765b052a05165b065a02150
private theorem box30328_19_gram192_checked : box30328_19_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram191_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram192_run (by decide +kernel)

private def box30328_19_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram191_right.bind (run row30328Orientation.signs 32 0x7086768587656583708380736073865353828052605287328532653232a0637063b865878276876560738653a2538253a3726372a072605287326532a05172a032a063b853b7658782b687658653a253a3726372a172a07287326532a05172a032a0b370873063b853b782b680b68653a3726372a172a072b052b271a05165b071b072a032a0b37063b853b7a372a172a072b071a05171b086a072a032a0b3708073a8538753a372a172b052b271a05165a072a032a021505310))).map Grid.toRows)
private def box30328_19_gram193_run0 : Option (Grid 12) := box30328_19_gram193_run0Rows.map Grid.ofRows
private theorem box30328_19_gram193_run0_eq : (box30328_19_gram191_right.bind (run row30328Orientation.signs 32 0x7086768587656583708380736073865353828052605287328532653232a0637063b865878276876560738653a2538253a3726372a072605287326532a05172a032a063b853b7658782b687658653a253a3726372a172a07287326532a05172a032a0b370873063b853b782b680b68653a3726372a172a072b052b271a05165b071b072a032a0b37063b853b7a372a172a072b071a05171b086a072a032a0b3708073a8538753a372a172b052b271a05165a072a032a021505310)) = box30328_19_gram193_run0 := by decide +kernel

private def box30328_19_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram193_run0.bind (run row30328Orientation.signs 32 0x7086768587656583708380736073865353828052605287328532653232a0637063b865878276876560738653a2538253a3726372a072605287326532a05172a032a063b853b7658782b687658653a253a3726372a172a07287326532a05172a032a0b370873063b853b782b680b68653a3726372a172a072b052))).map Grid.toRows)
private def box30328_19_gram193_run32 : Option (Grid 12) := box30328_19_gram193_run32Rows.map Grid.ofRows
private theorem box30328_19_gram193_run32_eq : (box30328_19_gram193_run0.bind (run row30328Orientation.signs 32 0x7086768587656583708380736073865353828052605287328532653232a0637063b865878276876560738653a2538253a3726372a072605287326532a05172a032a063b853b7658782b687658653a253a3726372a172a07287326532a05172a032a0b370873063b853b782b680b68653a3726372a172a072b052)) = box30328_19_gram193_run32 := by decide +kernel

private def box30328_19_gram193_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram193_run32.bind (run row30328Orientation.signs 29 0x7086768587656583708380736073865353828052605287328532653232a0637063b865878276876560738653a2538253a3726372a07260528732))).map Grid.toRows)
private def box30328_19_gram193_run64 : Option (Grid 12) := box30328_19_gram193_run64Rows.map Grid.ofRows
private theorem box30328_19_gram193_run64_eq : (box30328_19_gram193_run32.bind (run row30328Orientation.signs 29 0x7086768587656583708380736073865353828052605287328532653232a0637063b865878276876560738653a2538253a3726372a07260528732)) = box30328_19_gram193_run64 := by decide +kernel

private theorem box30328_19_gram193_run : box30328_19_gram191_right.bind (run row30328Orientation.signs 93 0x7086768587656583708380736073865353828052605287328532653232a0637063b865878276876560738653a2538253a3726372a072605287326532a05172a032a063b853b7658782b687658653a253a3726372a172a07287326532a05172a032a0b370873063b853b782b680b68653a3726372a172a072b052b271a05165b071b072a032a0b37063b853b7a372a172a072b071a05171b086a072a032a0b3708073a8538753a372a172b052b271a05165a072a032a021505310) = box30328_19_gram193_run64 :=
  run_from_eq row30328Orientation.signs 32 61 0x7086768587656583708380736073865353828052605287328532653232a0637063b865878276876560738653a2538253a3726372a072605287326532a05172a032a063b853b7658782b687658653a253a3726372a172a07287326532a05172a032a0b370873063b853b782b680b68653a3726372a172a072b052b271a05165b071b072a032a0b37063b853b7a372a172a072b071a05171b086a072a032a0b3708073a8538753a372a172b052b271a05165a072a032a021505310 box30328_19_gram193_run0_eq (run_from_eq row30328Orientation.signs 32 29 0x7086768587656583708380736073865353828052605287328532653232a0637063b865878276876560738653a2538253a3726372a072605287326532a05172a032a063b853b7658782b687658653a253a3726372a172a07287326532a05172a032a0b370873063b853b782b680b68653a3726372a172a072b052 box30328_19_gram193_run32_eq (box30328_19_gram193_run64_eq))

def box30328_19_gram193 : Tree 12 := .close 93 0x7086768587656583708380736073865353828052605287328532653232a0637063b865878276876560738653a2538253a3726372a072605287326532a05172a032a063b853b7658782b687658653a253a3726372a172a07287326532a05172a032a0b370873063b853b782b680b68653a3726372a172a072b052b271a05165b071b072a032a0b37063b853b7a372a172a072b071a05171b086a072a032a0b3708073a8538753a372a172b052b271a05165a072a032a021505310
private theorem box30328_19_gram193_checked : box30328_19_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram191_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram193_run (by decide +kernel)

def box30328_19_gram191 : Tree 12 := .split 62 0xa8b753b78753a372b3705310b3a032a0317031b7a3726072b071a051a6b0a1b071b0b3a072a032a0a672a372a0726072b052b271b071a051a1b071b072a032a0a37072b571a5a172a072b052b271b071a051a1b071b0712072b571a5b0a5b052a051a1b0b2a072a0b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75 0 5 (150100704149380) box30328_19_gram192 box30328_19_gram193
private theorem box30328_19_gram191_checked : box30328_19_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram181_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram191_run box30328_19_gram191_left_eq box30328_19_gram191_right_eq box30328_19_gram192_checked box30328_19_gram193_checked

def box30328_19_gram181 : Tree 12 := .split 0 0x0 5 7 (-186226320703543) box30328_19_gram182 box30328_19_gram191
private theorem box30328_19_gram181_checked : box30328_19_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram180_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram181_run box30328_19_gram181_left_eq box30328_19_gram181_right_eq box30328_19_gram182_checked box30328_19_gram191_checked

private theorem box30328_19_gram194_run : box30328_19_gram180_right.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram180_right :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram180_right

private def box30328_19_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram180_right 0 0 5 7 (-186226320703543) false).map Grid.toRows)
private def box30328_19_gram194_left : Option (Grid 12) := box30328_19_gram194_leftRows.map Grid.ofRows
private theorem box30328_19_gram194_left_eq : splitChild? row30328Orientation.signs box30328_19_gram180_right 0 0 5 7 (-186226320703543) false = box30328_19_gram194_left := by decide +kernel

private def box30328_19_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram180_right 0 0 5 7 (-186226320703543) true).map Grid.toRows)
private def box30328_19_gram194_right : Option (Grid 12) := box30328_19_gram194_rightRows.map Grid.ofRows
private theorem box30328_19_gram194_right_eq : splitChild? row30328Orientation.signs box30328_19_gram180_right 0 0 5 7 (-186226320703543) true = box30328_19_gram194_right := by decide +kernel

private def box30328_19_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram194_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram195_run0 : Option (Grid 12) := box30328_19_gram195_run0Rows.map Grid.ofRows
private theorem box30328_19_gram195_run0_eq : (box30328_19_gram194_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram195_run0 := by decide +kernel

private theorem box30328_19_gram195_run : box30328_19_gram194_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram195_run0 :=
  box30328_19_gram195_run0_eq

def box30328_19_gram195 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram195_checked : box30328_19_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram194_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram195_run (by decide +kernel)

private def box30328_19_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram194_right.bind (run row30328Orientation.signs 23 0x72b571a5a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram196_run0 : Option (Grid 12) := box30328_19_gram196_run0Rows.map Grid.ofRows
private theorem box30328_19_gram196_run0_eq : (box30328_19_gram194_right.bind (run row30328Orientation.signs 23 0x72b571a5a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_19_gram196_run0 := by decide +kernel

private theorem box30328_19_gram196_run : box30328_19_gram194_right.bind (run row30328Orientation.signs 23 0x72b571a5a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b5b2a5ba75) = box30328_19_gram196_run0 :=
  box30328_19_gram196_run0_eq

private def box30328_19_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram196_run0 0 0 0 5 (150100704149380) false).map Grid.toRows)
private def box30328_19_gram196_left : Option (Grid 12) := box30328_19_gram196_leftRows.map Grid.ofRows
private theorem box30328_19_gram196_left_eq : splitChild? row30328Orientation.signs box30328_19_gram196_run0 0 0 0 5 (150100704149380) false = box30328_19_gram196_left := by decide +kernel

private def box30328_19_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram196_run0 0 0 0 5 (150100704149380) true).map Grid.toRows)
private def box30328_19_gram196_right : Option (Grid 12) := box30328_19_gram196_rightRows.map Grid.ofRows
private theorem box30328_19_gram196_right_eq : splitChild? row30328Orientation.signs box30328_19_gram196_run0 0 0 0 5 (150100704149380) true = box30328_19_gram196_right := by decide +kernel

private def box30328_19_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram196_left.bind (run row30328Orientation.signs 13 0xa37232a0b3a0a37271b072a032a03120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_19_gram197_run0 : Option (Grid 12) := box30328_19_gram197_run0Rows.map Grid.ofRows
private theorem box30328_19_gram197_run0_eq : (box30328_19_gram196_left.bind (run row30328Orientation.signs 13 0xa37232a0b3a0a37271b072a032a03120a0b5b0a5b052a0512150)) = box30328_19_gram197_run0 := by decide +kernel

private theorem box30328_19_gram197_run : box30328_19_gram196_left.bind (run row30328Orientation.signs 13 0xa37232a0b3a0a37271b072a032a03120a0b5b0a5b052a0512150) = box30328_19_gram197_run0 :=
  box30328_19_gram197_run0_eq

private def box30328_19_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram197_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram197_left : Option (Grid 12) := box30328_19_gram197_leftRows.map Grid.ofRows
private theorem box30328_19_gram197_left_eq : splitChild? row30328Orientation.signs box30328_19_gram197_run0 0 0 0 7 (104195473702612) false = box30328_19_gram197_left := by decide +kernel

private def box30328_19_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram197_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram197_right : Option (Grid 12) := box30328_19_gram197_rightRows.map Grid.ofRows
private theorem box30328_19_gram197_right_eq : splitChild? row30328Orientation.signs box30328_19_gram197_run0 0 0 0 7 (104195473702612) true = box30328_19_gram197_right := by decide +kernel

private def box30328_19_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram197_left.bind (run row30328Orientation.signs 32 0x852082b6805286b08650652060b882b680b6867380738762b07165b086a072a063b882b686738073a8538253a672a372a07263b8a8b7867382738753a253a372637253103210317053b73172607271b072a0b370))).map Grid.toRows)
private def box30328_19_gram198_run0 : Option (Grid 12) := box30328_19_gram198_run0Rows.map Grid.ofRows
private theorem box30328_19_gram198_run0_eq : (box30328_19_gram197_left.bind (run row30328Orientation.signs 32 0x852082b6805286b08650652060b882b680b6867380738762b07165b086a072a063b882b686738073a8538253a672a372a07263b8a8b7867382738753a253a372637253103210317053b73172607271b072a0b370)) = box30328_19_gram198_run0 := by decide +kernel

private def box30328_19_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram198_run0.bind (run row30328Orientation.signs 10 0x852082b6805286b08650652060b882b680b68673))).map Grid.toRows)
private def box30328_19_gram198_run32 : Option (Grid 12) := box30328_19_gram198_run32Rows.map Grid.ofRows
private theorem box30328_19_gram198_run32_eq : (box30328_19_gram198_run0.bind (run row30328Orientation.signs 10 0x852082b6805286b08650652060b882b680b68673)) = box30328_19_gram198_run32 := by decide +kernel

private theorem box30328_19_gram198_run : box30328_19_gram197_left.bind (run row30328Orientation.signs 42 0x852082b6805286b08650652060b882b680b6867380738762b07165b086a072a063b882b686738073a8538253a672a372a07263b8a8b7867382738753a253a372637253103210317053b73172607271b072a0b370) = box30328_19_gram198_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x852082b6805286b08650652060b882b680b6867380738762b07165b086a072a063b882b686738073a8538253a672a372a07263b8a8b7867382738753a253a372637253103210317053b73172607271b072a0b370 box30328_19_gram198_run0_eq (box30328_19_gram198_run32_eq)

def box30328_19_gram198 : Tree 12 := .close 42 0x852082b6805286b08650652060b882b680b6867380738762b07165b086a072a063b882b686738073a8538253a672a372a07263b8a8b7867382738753a253a372637253103210317053b73172607271b072a0b370
private theorem box30328_19_gram198_checked : box30328_19_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram197_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram198_run (by decide +kernel)

private def box30328_19_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram197_right.bind (run row30328Orientation.signs 11 0x8230a8b78073875353103210b3703170317232a07230))).map Grid.toRows)
private def box30328_19_gram199_run0 : Option (Grid 12) := box30328_19_gram199_run0Rows.map Grid.ofRows
private theorem box30328_19_gram199_run0_eq : (box30328_19_gram197_right.bind (run row30328Orientation.signs 11 0x8230a8b78073875353103210b3703170317232a07230)) = box30328_19_gram199_run0 := by decide +kernel

private theorem box30328_19_gram199_run : box30328_19_gram197_right.bind (run row30328Orientation.signs 11 0x8230a8b78073875353103210b3703170317232a07230) = box30328_19_gram199_run0 :=
  box30328_19_gram199_run0_eq

private def box30328_19_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram199_run0 0 0 5 7 (-175598359951394) false).map Grid.toRows)
private def box30328_19_gram199_left : Option (Grid 12) := box30328_19_gram199_leftRows.map Grid.ofRows
private theorem box30328_19_gram199_left_eq : splitChild? row30328Orientation.signs box30328_19_gram199_run0 0 0 5 7 (-175598359951394) false = box30328_19_gram199_left := by decide +kernel

private def box30328_19_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram199_run0 0 0 5 7 (-175598359951394) true).map Grid.toRows)
private def box30328_19_gram199_right : Option (Grid 12) := box30328_19_gram199_rightRows.map Grid.ofRows
private theorem box30328_19_gram199_right_eq : splitChild? row30328Orientation.signs box30328_19_gram199_run0 0 0 5 7 (-175598359951394) true = box30328_19_gram199_right := by decide +kernel

private def box30328_19_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram199_left.bind (run row30328Orientation.signs 25 0xb086608565838073876280526052653286b086a0657063b882b6b07586738073a85387538253a67265726372607253707250))).map Grid.toRows)
private def box30328_19_gram200_run0 : Option (Grid 12) := box30328_19_gram200_run0Rows.map Grid.ofRows
private theorem box30328_19_gram200_run0_eq : (box30328_19_gram199_left.bind (run row30328Orientation.signs 25 0xb086608565838073876280526052653286b086a0657063b882b6b07586738073a85387538253a67265726372607253707250)) = box30328_19_gram200_run0 := by decide +kernel

private theorem box30328_19_gram200_run : box30328_19_gram199_left.bind (run row30328Orientation.signs 25 0xb086608565838073876280526052653286b086a0657063b882b6b07586738073a85387538253a67265726372607253707250) = box30328_19_gram200_run0 :=
  box30328_19_gram200_run0_eq

def box30328_19_gram200 : Tree 12 := .close 25 0xb086608565838073876280526052653286b086a0657063b882b6b07586738073a85387538253a67265726372607253707250
private theorem box30328_19_gram200_checked : box30328_19_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram199_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram200_run (by decide +kernel)

private def box30328_19_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram199_right.bind (run row30328Orientation.signs 21 0x80738762805282b6825386a0b2a072a0531032108073a8538753a253a672a3726072317053b772b571a5))).map Grid.toRows)
private def box30328_19_gram201_run0 : Option (Grid 12) := box30328_19_gram201_run0Rows.map Grid.ofRows
private theorem box30328_19_gram201_run0_eq : (box30328_19_gram199_right.bind (run row30328Orientation.signs 21 0x80738762805282b6825386a0b2a072a0531032108073a8538753a253a672a3726072317053b772b571a5)) = box30328_19_gram201_run0 := by decide +kernel

private theorem box30328_19_gram201_run : box30328_19_gram199_right.bind (run row30328Orientation.signs 21 0x80738762805282b6825386a0b2a072a0531032108073a8538753a253a672a3726072317053b772b571a5) = box30328_19_gram201_run0 :=
  box30328_19_gram201_run0_eq

def box30328_19_gram201 : Tree 12 := .close 21 0x80738762805282b6825386a0b2a072a0531032108073a8538753a253a672a3726072317053b772b571a5
private theorem box30328_19_gram201_checked : box30328_19_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram199_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram201_run (by decide +kernel)

def box30328_19_gram199 : Tree 12 := .split 11 0x8230a8b78073875353103210b3703170317232a07230 5 7 (-175598359951394) box30328_19_gram200 box30328_19_gram201
private theorem box30328_19_gram199_checked : box30328_19_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram197_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram199_run box30328_19_gram199_left_eq box30328_19_gram199_right_eq box30328_19_gram200_checked box30328_19_gram201_checked

def box30328_19_gram197 : Tree 12 := .split 13 0xa37232a0b3a0a37271b072a032a03120a0b5b0a5b052a0512150 0 7 (104195473702612) box30328_19_gram198 box30328_19_gram199
private theorem box30328_19_gram197_checked : box30328_19_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram196_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram197_run box30328_19_gram197_left_eq box30328_19_gram197_right_eq box30328_19_gram198_checked box30328_19_gram199_checked

private def box30328_19_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram196_right.bind (run row30328Orientation.signs 22 0x72b571a5b052a051a1b0b3a0b2a0a8b7a0b5b05287b0b0a58073a051a1b0b2a0a370a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_19_gram202_run0 : Option (Grid 12) := box30328_19_gram202_run0Rows.map Grid.ofRows
private theorem box30328_19_gram202_run0_eq : (box30328_19_gram196_right.bind (run row30328Orientation.signs 22 0x72b571a5b052a051a1b0b3a0b2a0a8b7a0b5b05287b0b0a58073a051a1b0b2a0a370a0b5b0a5b052a0512150)) = box30328_19_gram202_run0 := by decide +kernel

private theorem box30328_19_gram202_run : box30328_19_gram196_right.bind (run row30328Orientation.signs 22 0x72b571a5b052a051a1b0b3a0b2a0a8b7a0b5b05287b0b0a58073a051a1b0b2a0a370a0b5b0a5b052a0512150) = box30328_19_gram202_run0 :=
  box30328_19_gram202_run0_eq

private def box30328_19_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram202_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram202_left : Option (Grid 12) := box30328_19_gram202_leftRows.map Grid.ofRows
private theorem box30328_19_gram202_left_eq : splitChild? row30328Orientation.signs box30328_19_gram202_run0 0 0 0 7 (104195473702612) false = box30328_19_gram202_left := by decide +kernel

private def box30328_19_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram202_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram202_right : Option (Grid 12) := box30328_19_gram202_rightRows.map Grid.ofRows
private theorem box30328_19_gram202_right_eq : splitChild? row30328Orientation.signs box30328_19_gram202_run0 0 0 0 7 (104195473702612) true = box30328_19_gram202_right := by decide +kernel

private def box30328_19_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram202_left.bind (run row30328Orientation.signs 32 0x852082768073825353828762805286b072a08670873082b6a0b58073a2538672a3728762b0528052b2a072a082b6a0b5a2538253a3728670823080738753a253a37253103210317053b73172607271b072a032a0b370a370))).map Grid.toRows)
private def box30328_19_gram203_run0 : Option (Grid 12) := box30328_19_gram203_run0Rows.map Grid.ofRows
private theorem box30328_19_gram203_run0_eq : (box30328_19_gram202_left.bind (run row30328Orientation.signs 32 0x852082768073825353828762805286b072a08670873082b6a0b58073a2538672a3728762b0528052b2a072a082b6a0b5a2538253a3728670823080738753a253a37253103210317053b73172607271b072a032a0b370a370)) = box30328_19_gram203_run0 := by decide +kernel

private def box30328_19_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram203_run0.bind (run row30328Orientation.signs 12 0x852082768073825353828762805286b072a08670873082b6))).map Grid.toRows)
private def box30328_19_gram203_run32 : Option (Grid 12) := box30328_19_gram203_run32Rows.map Grid.ofRows
private theorem box30328_19_gram203_run32_eq : (box30328_19_gram203_run0.bind (run row30328Orientation.signs 12 0x852082768073825353828762805286b072a08670873082b6)) = box30328_19_gram203_run32 := by decide +kernel

private theorem box30328_19_gram203_run : box30328_19_gram202_left.bind (run row30328Orientation.signs 44 0x852082768073825353828762805286b072a08670873082b6a0b58073a2538672a3728762b0528052b2a072a082b6a0b5a2538253a3728670823080738753a253a37253103210317053b73172607271b072a032a0b370a370) = box30328_19_gram203_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x852082768073825353828762805286b072a08670873082b6a0b58073a2538672a3728762b0528052b2a072a082b6a0b5a2538253a3728670823080738753a253a37253103210317053b73172607271b072a032a0b370a370 box30328_19_gram203_run0_eq (box30328_19_gram203_run32_eq)

def box30328_19_gram203 : Tree 12 := .close 44 0x852082768073825353828762805286b072a08670873082b6a0b58073a2538672a3728762b0528052b2a072a082b6a0b5a2538253a3728670823080738753a253a37253103210317053b73172607271b072a032a0b370a370
private theorem box30328_19_gram203_checked : box30328_19_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram202_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram203_run (by decide +kernel)

private def box30328_19_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram202_right.bind (run row30328Orientation.signs 20 0x8052853232a082b68253a37286b086a032a082308073a8538753a672a37260725370327072507230))).map Grid.toRows)
private def box30328_19_gram204_run0 : Option (Grid 12) := box30328_19_gram204_run0Rows.map Grid.ofRows
private theorem box30328_19_gram204_run0_eq : (box30328_19_gram202_right.bind (run row30328Orientation.signs 20 0x8052853232a082b68253a37286b086a032a082308073a8538753a672a37260725370327072507230)) = box30328_19_gram204_run0 := by decide +kernel

private theorem box30328_19_gram204_run : box30328_19_gram202_right.bind (run row30328Orientation.signs 20 0x8052853232a082b68253a37286b086a032a082308073a8538753a672a37260725370327072507230) = box30328_19_gram204_run0 :=
  box30328_19_gram204_run0_eq

def box30328_19_gram204 : Tree 12 := .close 20 0x8052853232a082b68253a37286b086a032a082308073a8538753a672a37260725370327072507230
private theorem box30328_19_gram204_checked : box30328_19_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram202_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram204_run (by decide +kernel)

def box30328_19_gram202 : Tree 12 := .split 22 0x72b571a5b052a051a1b0b3a0b2a0a8b7a0b5b05287b0b0a58073a051a1b0b2a0a370a0b5b0a5b052a0512150 0 7 (104195473702612) box30328_19_gram203 box30328_19_gram204
private theorem box30328_19_gram202_checked : box30328_19_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram196_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram202_run box30328_19_gram202_left_eq box30328_19_gram202_right_eq box30328_19_gram203_checked box30328_19_gram204_checked

def box30328_19_gram196 : Tree 12 := .split 23 0x72b571a5a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b5b2a5ba75 0 5 (150100704149380) box30328_19_gram197 box30328_19_gram202
private theorem box30328_19_gram196_checked : box30328_19_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram194_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram196_run box30328_19_gram196_left_eq box30328_19_gram196_right_eq box30328_19_gram197_checked box30328_19_gram202_checked

def box30328_19_gram194 : Tree 12 := .split 0 0x0 5 7 (-186226320703543) box30328_19_gram195 box30328_19_gram196
private theorem box30328_19_gram194_checked : box30328_19_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram180_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram194_run box30328_19_gram194_left_eq box30328_19_gram194_right_eq box30328_19_gram195_checked box30328_19_gram196_checked

def box30328_19_gram180 : Tree 12 := .split 3 0xb052a0512150 0 7 (92719166090920) box30328_19_gram181 box30328_19_gram194
theorem box30328_19_gram180_checked : box30328_19_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram142_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram180_run box30328_19_gram180_left_eq box30328_19_gram180_right_eq box30328_19_gram181_checked box30328_19_gram194_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
