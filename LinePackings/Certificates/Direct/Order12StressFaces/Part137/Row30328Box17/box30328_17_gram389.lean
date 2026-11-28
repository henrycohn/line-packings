module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_17_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram371_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_17_gram389_run0 : Option (Grid 12) := box30328_17_gram389_run0Rows.map Grid.ofRows
private theorem box30328_17_gram389_run0_eq : (box30328_17_gram371_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_17_gram389_run0 := by decide +kernel

private theorem box30328_17_gram389_run : box30328_17_gram371_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_17_gram389_run0 :=
  box30328_17_gram389_run0_eq

private def box30328_17_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram389_run0 0 0 0 7 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram389_left : Option (Grid 12) := box30328_17_gram389_leftRows.map Grid.ofRows
private theorem box30328_17_gram389_left_eq : splitChild? row30328Orientation.signs box30328_17_gram389_run0 0 0 0 7 (137985745758451) false = box30328_17_gram389_left := by decide +kernel

private def box30328_17_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram389_run0 0 0 0 7 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram389_right : Option (Grid 12) := box30328_17_gram389_rightRows.map Grid.ofRows
private theorem box30328_17_gram389_right_eq : splitChild? row30328Orientation.signs box30328_17_gram389_run0 0 0 0 7 (137985745758451) true = box30328_17_gram389_right := by decide +kernel

private def box30328_17_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram389_left.bind (run row30328Orientation.signs 3 0x6372327072a0))).map Grid.toRows)
private def box30328_17_gram390_run0 : Option (Grid 12) := box30328_17_gram390_run0Rows.map Grid.ofRows
private theorem box30328_17_gram390_run0_eq : (box30328_17_gram389_left.bind (run row30328Orientation.signs 3 0x6372327072a0)) = box30328_17_gram390_run0 := by decide +kernel

private theorem box30328_17_gram390_run : box30328_17_gram389_left.bind (run row30328Orientation.signs 3 0x6372327072a0) = box30328_17_gram390_run0 :=
  box30328_17_gram390_run0_eq

private def box30328_17_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram390_run0 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram390_left : Option (Grid 12) := box30328_17_gram390_leftRows.map Grid.ofRows
private theorem box30328_17_gram390_left_eq : splitChild? row30328Orientation.signs box30328_17_gram390_run0 0 0 5 7 (-142641634079700) false = box30328_17_gram390_left := by decide +kernel

private def box30328_17_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram390_run0 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram390_right : Option (Grid 12) := box30328_17_gram390_rightRows.map Grid.ofRows
private theorem box30328_17_gram390_right_eq : splitChild? row30328Orientation.signs box30328_17_gram390_run0 0 0 5 7 (-142641634079700) true = box30328_17_gram390_right := by decide +kernel

private def box30328_17_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram390_left.bind (run row30328Orientation.signs 20 0xa37272a032a0a0b5a372b052b2a032a0a0b5b052b2a0a372b052b2a072a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_17_gram391_run0 : Option (Grid 12) := box30328_17_gram391_run0Rows.map Grid.ofRows
private theorem box30328_17_gram391_run0_eq : (box30328_17_gram390_left.bind (run row30328Orientation.signs 20 0xa37272a032a0a0b5a372b052b2a032a0a0b5b052b2a0a372b052b2a072a0a0b5b052b2a5b0a5ba75)) = box30328_17_gram391_run0 := by decide +kernel

private theorem box30328_17_gram391_run : box30328_17_gram390_left.bind (run row30328Orientation.signs 20 0xa37272a032a0a0b5a372b052b2a032a0a0b5b052b2a0a372b052b2a072a0a0b5b052b2a5b0a5ba75) = box30328_17_gram391_run0 :=
  box30328_17_gram391_run0_eq

private def box30328_17_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram391_run0 0 0 0 5 (149506922515527) false).map Grid.toRows)
private def box30328_17_gram391_left : Option (Grid 12) := box30328_17_gram391_leftRows.map Grid.ofRows
private theorem box30328_17_gram391_left_eq : splitChild? row30328Orientation.signs box30328_17_gram391_run0 0 0 0 5 (149506922515527) false = box30328_17_gram391_left := by decide +kernel

private def box30328_17_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram391_run0 0 0 0 5 (149506922515527) true).map Grid.toRows)
private def box30328_17_gram391_right : Option (Grid 12) := box30328_17_gram391_rightRows.map Grid.ofRows
private theorem box30328_17_gram391_right_eq : splitChild? row30328Orientation.signs box30328_17_gram391_run0 0 0 0 5 (149506922515527) true = box30328_17_gram391_right := by decide +kernel

private def box30328_17_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram391_left.bind (run row30328Orientation.signs 32 0x65206587876560738732653232a0873063b8a3b782b6865363706520531063b860733172805286a0b3a032a0823063b8a3b782b68073a853875386a0b3a05310a3b78073a85387533172a8b0b3a032a05310a8b7a3b753b7b0738073875331726052b3a032a0637071305310a3b753b7a672657231726052b3a072a032a0a3b7a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b56572a372b052b2a032a02150))).map Grid.toRows)
private def box30328_17_gram392_run0 : Option (Grid 12) := box30328_17_gram392_run0Rows.map Grid.ofRows
private theorem box30328_17_gram392_run0_eq : (box30328_17_gram391_left.bind (run row30328Orientation.signs 32 0x65206587876560738732653232a0873063b8a3b782b6865363706520531063b860733172805286a0b3a032a0823063b8a3b782b68073a853875386a0b3a05310a3b78073a85387533172a8b0b3a032a05310a8b7a3b753b7b0738073875331726052b3a032a0637071305310a3b753b7a672657231726052b3a072a032a0a3b7a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b56572a372b052b2a032a02150)) = box30328_17_gram392_run0 := by decide +kernel

private def box30328_17_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram392_run0.bind (run row30328Orientation.signs 32 0x65206587876560738732653232a0873063b8a3b782b6865363706520531063b860733172805286a0b3a032a0823063b8a3b782b68073a853875386a0b3a05310a3b78073a85387533172a8b0b3a032a05310a8b7a3b753b7b0738073875331726052b3a032a0637071305310a3b753b7a6726572))).map Grid.toRows)
private def box30328_17_gram392_run32 : Option (Grid 12) := box30328_17_gram392_run32Rows.map Grid.ofRows
private theorem box30328_17_gram392_run32_eq : (box30328_17_gram392_run0.bind (run row30328Orientation.signs 32 0x65206587876560738732653232a0873063b8a3b782b6865363706520531063b860733172805286a0b3a032a0823063b8a3b782b68073a853875386a0b3a05310a3b78073a85387533172a8b0b3a032a05310a8b7a3b753b7b0738073875331726052b3a032a0637071305310a3b753b7a6726572)) = box30328_17_gram392_run32 := by decide +kernel

private def box30328_17_gram392_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram392_run32.bind (run row30328Orientation.signs 26 0x65206587876560738732653232a0873063b8a3b782b6865363706520531063b860733172805286a0b3a032a0823063b8a3b782b6))).map Grid.toRows)
private def box30328_17_gram392_run64 : Option (Grid 12) := box30328_17_gram392_run64Rows.map Grid.ofRows
private theorem box30328_17_gram392_run64_eq : (box30328_17_gram392_run32.bind (run row30328Orientation.signs 26 0x65206587876560738732653232a0873063b8a3b782b6865363706520531063b860733172805286a0b3a032a0823063b8a3b782b6)) = box30328_17_gram392_run64 := by decide +kernel

private theorem box30328_17_gram392_run : box30328_17_gram391_left.bind (run row30328Orientation.signs 90 0x65206587876560738732653232a0873063b8a3b782b6865363706520531063b860733172805286a0b3a032a0823063b8a3b782b68073a853875386a0b3a05310a3b78073a85387533172a8b0b3a032a05310a8b7a3b753b7b0738073875331726052b3a032a0637071305310a3b753b7a672657231726052b3a072a032a0a3b7a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b56572a372b052b2a032a02150) = box30328_17_gram392_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0x65206587876560738732653232a0873063b8a3b782b6865363706520531063b860733172805286a0b3a032a0823063b8a3b782b68073a853875386a0b3a05310a3b78073a85387533172a8b0b3a032a05310a8b7a3b753b7b0738073875331726052b3a032a0637071305310a3b753b7a672657231726052b3a072a032a0a3b7a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b56572a372b052b2a032a02150 box30328_17_gram392_run0_eq (run_from_eq row30328Orientation.signs 32 26 0x65206587876560738732653232a0873063b8a3b782b6865363706520531063b860733172805286a0b3a032a0823063b8a3b782b68073a853875386a0b3a05310a3b78073a85387533172a8b0b3a032a05310a8b7a3b753b7b0738073875331726052b3a032a0637071305310a3b753b7a6726572 box30328_17_gram392_run32_eq (box30328_17_gram392_run64_eq))

def box30328_17_gram392 : Tree 12 := .close 90 0x65206587876560738732653232a0873063b8a3b782b6865363706520531063b860733172805286a0b3a032a0823063b8a3b782b68073a853875386a0b3a05310a3b78073a85387533172a8b0b3a032a05310a8b7a3b753b7b0738073875331726052b3a032a0637071305310a3b753b7a672657231726052b3a072a032a0a3b7a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b56572a372b052b2a032a02150
private theorem box30328_17_gram392_checked : box30328_17_gram392.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram391_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram392_run (by decide +kernel)

private def box30328_17_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram391_right.bind (run row30328Orientation.signs 32 0xa8b78073a8538753531053b73172b3a032a07130a3b7b3a0a3b7b3a0a3b765a0b3a0a3b73172605265a0b3a0a0b571a5a6726572a372b0526052a1b0b2a072a032a0a0b5b0a565722150))).map Grid.toRows)
private def box30328_17_gram393_run0 : Option (Grid 12) := box30328_17_gram393_run0Rows.map Grid.ofRows
private theorem box30328_17_gram393_run0_eq : (box30328_17_gram391_right.bind (run row30328Orientation.signs 32 0xa8b78073a8538753531053b73172b3a032a07130a3b7b3a0a3b7b3a0a3b765a0b3a0a3b73172605265a0b3a0a0b571a5a6726572a372b0526052a1b0b2a072a032a0a0b5b0a565722150)) = box30328_17_gram393_run0 := by decide +kernel

private def box30328_17_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram393_run0.bind (run row30328Orientation.signs 5 0xa8b78073a85387535310))).map Grid.toRows)
private def box30328_17_gram393_run32 : Option (Grid 12) := box30328_17_gram393_run32Rows.map Grid.ofRows
private theorem box30328_17_gram393_run32_eq : (box30328_17_gram393_run0.bind (run row30328Orientation.signs 5 0xa8b78073a85387535310)) = box30328_17_gram393_run32 := by decide +kernel

private theorem box30328_17_gram393_run : box30328_17_gram391_right.bind (run row30328Orientation.signs 37 0xa8b78073a8538753531053b73172b3a032a07130a3b7b3a0a3b7b3a0a3b765a0b3a0a3b73172605265a0b3a0a0b571a5a6726572a372b0526052a1b0b2a072a032a0a0b5b0a565722150) = box30328_17_gram393_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0xa8b78073a8538753531053b73172b3a032a07130a3b7b3a0a3b7b3a0a3b765a0b3a0a3b73172605265a0b3a0a0b571a5a6726572a372b0526052a1b0b2a072a032a0a0b5b0a565722150 box30328_17_gram393_run0_eq (box30328_17_gram393_run32_eq)

private def box30328_17_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram393_run32 0 0 0 7 (126464569001375) false).map Grid.toRows)
private def box30328_17_gram393_left : Option (Grid 12) := box30328_17_gram393_leftRows.map Grid.ofRows
private theorem box30328_17_gram393_left_eq : splitChild? row30328Orientation.signs box30328_17_gram393_run32 0 0 0 7 (126464569001375) false = box30328_17_gram393_left := by decide +kernel

private def box30328_17_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram393_run32 0 0 0 7 (126464569001375) true).map Grid.toRows)
private def box30328_17_gram393_right : Option (Grid 12) := box30328_17_gram393_rightRows.map Grid.ofRows
private theorem box30328_17_gram393_right_eq : splitChild? row30328Orientation.signs box30328_17_gram393_run32 0 0 0 7 (126464569001375) true = box30328_17_gram393_right := by decide +kernel

private def box30328_17_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram393_left.bind (run row30328Orientation.signs 24 0x60736052653263b8658386a0637063b8a8b786738073a853875360525310321063b8a672657286a072a0b37063703170))).map Grid.toRows)
private def box30328_17_gram394_run0 : Option (Grid 12) := box30328_17_gram394_run0Rows.map Grid.ofRows
private theorem box30328_17_gram394_run0_eq : (box30328_17_gram393_left.bind (run row30328Orientation.signs 24 0x60736052653263b8658386a0637063b8a8b786738073a853875360525310321063b8a672657286a072a0b37063703170)) = box30328_17_gram394_run0 := by decide +kernel

private theorem box30328_17_gram394_run : box30328_17_gram393_left.bind (run row30328Orientation.signs 24 0x60736052653263b8658386a0637063b8a8b786738073a853875360525310321063b8a672657286a072a0b37063703170) = box30328_17_gram394_run0 :=
  box30328_17_gram394_run0_eq

def box30328_17_gram394 : Tree 12 := .close 24 0x60736052653263b8658386a0637063b8a8b786738073a853875360525310321063b8a672657286a072a0b37063703170
private theorem box30328_17_gram394_checked : box30328_17_gram394.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram393_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram394_run (by decide +kernel)

private def box30328_17_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram393_right.bind (run row30328Orientation.signs 23 0x80b6b0868073b052605287b086b086a065a0b2a0a8b7b2a7b0a5a0738073a8538753a67265726072537072507230))).map Grid.toRows)
private def box30328_17_gram395_run0 : Option (Grid 12) := box30328_17_gram395_run0Rows.map Grid.ofRows
private theorem box30328_17_gram395_run0_eq : (box30328_17_gram393_right.bind (run row30328Orientation.signs 23 0x80b6b0868073b052605287b086b086a065a0b2a0a8b7b2a7b0a5a0738073a8538753a67265726072537072507230)) = box30328_17_gram395_run0 := by decide +kernel

private theorem box30328_17_gram395_run : box30328_17_gram393_right.bind (run row30328Orientation.signs 23 0x80b6b0868073b052605287b086b086a065a0b2a0a8b7b2a7b0a5a0738073a8538753a67265726072537072507230) = box30328_17_gram395_run0 :=
  box30328_17_gram395_run0_eq

def box30328_17_gram395 : Tree 12 := .close 23 0x80b6b0868073b052605287b086b086a065a0b2a0a8b7b2a7b0a5a0738073a8538753a67265726072537072507230
private theorem box30328_17_gram395_checked : box30328_17_gram395.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram393_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram395_run (by decide +kernel)

def box30328_17_gram393 : Tree 12 := .split 37 0xa8b78073a8538753531053b73172b3a032a07130a3b7b3a0a3b7b3a0a3b765a0b3a0a3b73172605265a0b3a0a0b571a5a6726572a372b0526052a1b0b2a072a032a0a0b5b0a565722150 0 7 (126464569001375) box30328_17_gram394 box30328_17_gram395
private theorem box30328_17_gram393_checked : box30328_17_gram393.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram391_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram393_run box30328_17_gram393_left_eq box30328_17_gram393_right_eq box30328_17_gram394_checked box30328_17_gram395_checked

def box30328_17_gram391 : Tree 12 := .split 20 0xa37272a032a0a0b5a372b052b2a032a0a0b5b052b2a0a372b052b2a072a0a0b5b052b2a5b0a5ba75 0 5 (149506922515527) box30328_17_gram392 box30328_17_gram393
private theorem box30328_17_gram391_checked : box30328_17_gram391.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram390_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram391_run box30328_17_gram391_left_eq box30328_17_gram391_right_eq box30328_17_gram392_checked box30328_17_gram393_checked

private def box30328_17_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram390_right.bind (run row30328Orientation.signs 12 0xb2a6a672a37272a0a0b58073b05265a7b3a787b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram396_run0 : Option (Grid 12) := box30328_17_gram396_run0Rows.map Grid.ofRows
private theorem box30328_17_gram396_run0_eq : (box30328_17_gram390_right.bind (run row30328Orientation.signs 12 0xb2a6a672a37272a0a0b58073b05265a7b3a787b5b2a5ba75)) = box30328_17_gram396_run0 := by decide +kernel

private theorem box30328_17_gram396_run : box30328_17_gram390_right.bind (run row30328Orientation.signs 12 0xb2a6a672a37272a0a0b58073b05265a7b3a787b5b2a5ba75) = box30328_17_gram396_run0 :=
  box30328_17_gram396_run0_eq

private def box30328_17_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram396_run0 0 0 0 5 (149506922515527) false).map Grid.toRows)
private def box30328_17_gram396_left : Option (Grid 12) := box30328_17_gram396_leftRows.map Grid.ofRows
private theorem box30328_17_gram396_left_eq : splitChild? row30328Orientation.signs box30328_17_gram396_run0 0 0 0 5 (149506922515527) false = box30328_17_gram396_left := by decide +kernel

private def box30328_17_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram396_run0 0 0 0 5 (149506922515527) true).map Grid.toRows)
private def box30328_17_gram396_right : Option (Grid 12) := box30328_17_gram396_rightRows.map Grid.ofRows
private theorem box30328_17_gram396_right_eq : splitChild? row30328Orientation.signs box30328_17_gram396_run0 0 0 0 5 (149506922515527) true = box30328_17_gram396_right := by decide +kernel

private def box30328_17_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram396_left.bind (run row30328Orientation.signs 4 0xa0b5b0a5b0522150))).map Grid.toRows)
private def box30328_17_gram397_run0 : Option (Grid 12) := box30328_17_gram397_run0Rows.map Grid.ofRows
private theorem box30328_17_gram397_run0_eq : (box30328_17_gram396_left.bind (run row30328Orientation.signs 4 0xa0b5b0a5b0522150)) = box30328_17_gram397_run0 := by decide +kernel

private theorem box30328_17_gram397_run : box30328_17_gram396_left.bind (run row30328Orientation.signs 4 0xa0b5b0a5b0522150) = box30328_17_gram397_run0 :=
  box30328_17_gram397_run0_eq

private def box30328_17_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram397_run0 0 0 0 7 (126464569001375) false).map Grid.toRows)
private def box30328_17_gram397_left : Option (Grid 12) := box30328_17_gram397_leftRows.map Grid.ofRows
private theorem box30328_17_gram397_left_eq : splitChild? row30328Orientation.signs box30328_17_gram397_run0 0 0 0 7 (126464569001375) false = box30328_17_gram397_left := by decide +kernel

private def box30328_17_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram397_run0 0 0 0 7 (126464569001375) true).map Grid.toRows)
private def box30328_17_gram397_right : Option (Grid 12) := box30328_17_gram397_rightRows.map Grid.ofRows
private theorem box30328_17_gram397_right_eq : splitChild? row30328Orientation.signs box30328_17_gram397_run0 0 0 0 7 (126464569001375) true = box30328_17_gram397_right := by decide +kernel

private def box30328_17_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram397_left.bind (run row30328Orientation.signs 32 0x763063b860b880b6b0738073865365726372607272a032a0b370b310531063b8a0b753a7b0a7a2b5b1a58675b27587656572a3723172b052b271a051b3a072a032a03120a1b771a5a372a172a072b052b27172a032707120))).map Grid.toRows)
private def box30328_17_gram398_run0 : Option (Grid 12) := box30328_17_gram398_run0Rows.map Grid.ofRows
private theorem box30328_17_gram398_run0_eq : (box30328_17_gram397_left.bind (run row30328Orientation.signs 32 0x763063b860b880b6b0738073865365726372607272a032a0b370b310531063b8a0b753a7b0a7a2b5b1a58675b27587656572a3723172b052b271a051b3a072a032a03120a1b771a5a372a172a072b052b27172a032707120)) = box30328_17_gram398_run0 := by decide +kernel

private def box30328_17_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram398_run0.bind (run row30328Orientation.signs 12 0x763063b860b880b6b0738073865365726372607272a032a0))).map Grid.toRows)
private def box30328_17_gram398_run32 : Option (Grid 12) := box30328_17_gram398_run32Rows.map Grid.ofRows
private theorem box30328_17_gram398_run32_eq : (box30328_17_gram398_run0.bind (run row30328Orientation.signs 12 0x763063b860b880b6b0738073865365726372607272a032a0)) = box30328_17_gram398_run32 := by decide +kernel

private theorem box30328_17_gram398_run : box30328_17_gram397_left.bind (run row30328Orientation.signs 44 0x763063b860b880b6b0738073865365726372607272a032a0b370b310531063b8a0b753a7b0a7a2b5b1a58675b27587656572a3723172b052b271a051b3a072a032a03120a1b771a5a372a172a072b052b27172a032707120) = box30328_17_gram398_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x763063b860b880b6b0738073865365726372607272a032a0b370b310531063b8a0b753a7b0a7a2b5b1a58675b27587656572a3723172b052b271a051b3a072a032a03120a1b771a5a372a172a072b052b27172a032707120 box30328_17_gram398_run0_eq (box30328_17_gram398_run32_eq)

def box30328_17_gram398 : Tree 12 := .close 44 0x763063b860b880b6b0738073865365726372607272a032a0b370b310531063b8a0b753a7b0a7a2b5b1a58675b27587656572a3723172b052b271a051b3a072a032a03120a1b771a5a372a172a072b052b27172a032707120
private theorem box30328_17_gram398_checked : box30328_17_gram398.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram397_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram398_run (by decide +kernel)

private def box30328_17_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram397_right.bind (run row30328Orientation.signs 32 0x763063b886536572b3a072a063708650531063b853a7a2b5b2756572a3723172a0726072b052b3a072a086503120b210b0a7a07380736572a372a0726072327072307120))).map Grid.toRows)
private def box30328_17_gram399_run0 : Option (Grid 12) := box30328_17_gram399_run0Rows.map Grid.ofRows
private theorem box30328_17_gram399_run0_eq : (box30328_17_gram397_right.bind (run row30328Orientation.signs 32 0x763063b886536572b3a072a063708650531063b853a7a2b5b2756572a3723172a0726072b052b3a072a086503120b210b0a7a07380736572a372a0726072327072307120)) = box30328_17_gram399_run0 := by decide +kernel

private def box30328_17_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram399_run0.bind (run row30328Orientation.signs 2 0x763063b8))).map Grid.toRows)
private def box30328_17_gram399_run32 : Option (Grid 12) := box30328_17_gram399_run32Rows.map Grid.ofRows
private theorem box30328_17_gram399_run32_eq : (box30328_17_gram399_run0.bind (run row30328Orientation.signs 2 0x763063b8)) = box30328_17_gram399_run32 := by decide +kernel

private theorem box30328_17_gram399_run : box30328_17_gram397_right.bind (run row30328Orientation.signs 34 0x763063b886536572b3a072a063708650531063b853a7a2b5b2756572a3723172a0726072b052b3a072a086503120b210b0a7a07380736572a372a0726072327072307120) = box30328_17_gram399_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x763063b886536572b3a072a063708650531063b853a7a2b5b2756572a3723172a0726072b052b3a072a086503120b210b0a7a07380736572a372a0726072327072307120 box30328_17_gram399_run0_eq (box30328_17_gram399_run32_eq)

def box30328_17_gram399 : Tree 12 := .close 34 0x763063b886536572b3a072a063708650531063b853a7a2b5b2756572a3723172a0726072b052b3a072a086503120b210b0a7a07380736572a372a0726072327072307120
private theorem box30328_17_gram399_checked : box30328_17_gram399.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram397_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram399_run (by decide +kernel)

def box30328_17_gram397 : Tree 12 := .split 4 0xa0b5b0a5b0522150 0 7 (126464569001375) box30328_17_gram398 box30328_17_gram399
private theorem box30328_17_gram397_checked : box30328_17_gram397.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram396_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram397_run box30328_17_gram397_left_eq box30328_17_gram397_right_eq box30328_17_gram398_checked box30328_17_gram399_checked

private def box30328_17_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram396_right.bind (run row30328Orientation.signs 32 0xa3b753b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b0733172b052b3a0b2a0a3b7a2b5a0b571a5b073b052a1b0b3a0b2a072a0a3b7a2b5a0b5b073b052b3a0b2a032a0a3b7a2b5a0b5b0a5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b0a5b052b3a0b2a0a0b5b0a5a372b052b2a072a032a07130a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a032a03120a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_17_gram400_run0 : Option (Grid 12) := box30328_17_gram400_run0Rows.map Grid.ofRows
private theorem box30328_17_gram400_run0_eq : (box30328_17_gram396_right.bind (run row30328Orientation.signs 32 0xa3b753b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b0733172b052b3a0b2a0a3b7a2b5a0b571a5b073b052a1b0b3a0b2a072a0a3b7a2b5a0b5b073b052b3a0b2a032a0a3b7a2b5a0b5b0a5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b0a5b052b3a0b2a0a0b5b0a5a372b052b2a072a032a07130a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a032a03120a0b5b0a5b0522150)) = box30328_17_gram400_run0 := by decide +kernel

private def box30328_17_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram400_run0.bind (run row30328Orientation.signs 32 0xa3b753b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b0733172b052b3a0b2a0a3b7a2b5a0b571a5b073b052a1b0b3a0b2a072a0a3b7a2b5a0b5b073b052b3a0b2a032a0a3b7a2b5a0b5b0a5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5))).map Grid.toRows)
private def box30328_17_gram400_run32 : Option (Grid 12) := box30328_17_gram400_run32Rows.map Grid.ofRows
private theorem box30328_17_gram400_run32_eq : (box30328_17_gram400_run0.bind (run row30328Orientation.signs 32 0xa3b753b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b0733172b052b3a0b2a0a3b7a2b5a0b571a5b073b052a1b0b3a0b2a072a0a3b7a2b5a0b5b073b052b3a0b2a032a0a3b7a2b5a0b5b0a5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5)) = box30328_17_gram400_run32 := by decide +kernel

private def box30328_17_gram400_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram400_run32.bind (run row30328Orientation.signs 26 0xa3b753b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b0733172b052b3a0b2a0a3b7))).map Grid.toRows)
private def box30328_17_gram400_run64 : Option (Grid 12) := box30328_17_gram400_run64Rows.map Grid.ofRows
private theorem box30328_17_gram400_run64_eq : (box30328_17_gram400_run32.bind (run row30328Orientation.signs 26 0xa3b753b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b0733172b052b3a0b2a0a3b7)) = box30328_17_gram400_run64 := by decide +kernel

private theorem box30328_17_gram400_run : box30328_17_gram396_right.bind (run row30328Orientation.signs 90 0xa3b753b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b0733172b052b3a0b2a0a3b7a2b5a0b571a5b073b052a1b0b3a0b2a072a0a3b7a2b5a0b5b073b052b3a0b2a032a0a3b7a2b5a0b5b0a5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b0a5b052b3a0b2a0a0b5b0a5a372b052b2a072a032a07130a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a032a03120a0b5b0a5b0522150) = box30328_17_gram400_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0xa3b753b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b0733172b052b3a0b2a0a3b7a2b5a0b571a5b073b052a1b0b3a0b2a072a0a3b7a2b5a0b5b073b052b3a0b2a032a0a3b7a2b5a0b5b0a5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b0a5b052b3a0b2a0a0b5b0a5a372b052b2a072a032a07130a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a032a03120a0b5b0a5b0522150 box30328_17_gram400_run0_eq (run_from_eq row30328Orientation.signs 32 26 0xa3b753b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b0733172b052b3a0b2a0a3b7a2b5a0b571a5b073b052a1b0b3a0b2a072a0a3b7a2b5a0b5b073b052b3a0b2a032a0a3b7a2b5a0b5b0a5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5 box30328_17_gram400_run32_eq (box30328_17_gram400_run64_eq))

private def box30328_17_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram400_run64 0 0 0 7 (126464569001375) false).map Grid.toRows)
private def box30328_17_gram400_left : Option (Grid 12) := box30328_17_gram400_leftRows.map Grid.ofRows
private theorem box30328_17_gram400_left_eq : splitChild? row30328Orientation.signs box30328_17_gram400_run64 0 0 0 7 (126464569001375) false = box30328_17_gram400_left := by decide +kernel

private def box30328_17_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram400_run64 0 0 0 7 (126464569001375) true).map Grid.toRows)
private def box30328_17_gram400_right : Option (Grid 12) := box30328_17_gram400_rightRows.map Grid.ofRows
private theorem box30328_17_gram400_right_eq : splitChild? row30328Orientation.signs box30328_17_gram400_run64 0 0 0 7 (126464569001375) true = box30328_17_gram400_right := by decide +kernel

private def box30328_17_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram400_left.bind (run row30328Orientation.signs 32 0x8053538250828052853232a053a782b6a2b5b275807386538253a372a072653282a072a032a06370531063b8a8b753a7a2b58675b2758765a8536572a3723172a0726072b3a072a032a0823071305310))).map Grid.toRows)
private def box30328_17_gram401_run0 : Option (Grid 12) := box30328_17_gram401_run0Rows.map Grid.ofRows
private theorem box30328_17_gram401_run0_eq : (box30328_17_gram400_left.bind (run row30328Orientation.signs 32 0x8053538250828052853232a053a782b6a2b5b275807386538253a372a072653282a072a032a06370531063b8a8b753a7a2b58675b2758765a8536572a3723172a0726072b3a072a032a0823071305310)) = box30328_17_gram401_run0 := by decide +kernel

private def box30328_17_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram401_run0.bind (run row30328Orientation.signs 8 0x8053538250828052853232a053a782b6))).map Grid.toRows)
private def box30328_17_gram401_run32 : Option (Grid 12) := box30328_17_gram401_run32Rows.map Grid.ofRows
private theorem box30328_17_gram401_run32_eq : (box30328_17_gram401_run0.bind (run row30328Orientation.signs 8 0x8053538250828052853232a053a782b6)) = box30328_17_gram401_run32 := by decide +kernel

private theorem box30328_17_gram401_run : box30328_17_gram400_left.bind (run row30328Orientation.signs 40 0x8053538250828052853232a053a782b6a2b5b275807386538253a372a072653282a072a032a06370531063b8a8b753a7a2b58675b2758765a8536572a3723172a0726072b3a072a032a0823071305310) = box30328_17_gram401_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x8053538250828052853232a053a782b6a2b5b275807386538253a372a072653282a072a032a06370531063b8a8b753a7a2b58675b2758765a8536572a3723172a0726072b3a072a032a0823071305310 box30328_17_gram401_run0_eq (box30328_17_gram401_run32_eq)

def box30328_17_gram401 : Tree 12 := .close 40 0x8053538250828052853232a053a782b6a2b5b275807386538253a372a072653282a072a032a06370531063b8a8b753a7a2b58675b2758765a8536572a3723172a0726072b3a072a032a0823071305310
private theorem box30328_17_gram401_checked : box30328_17_gram401.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram400_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram401_run (by decide +kernel)

private def box30328_17_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram400_right.bind (run row30328Orientation.signs 32 0x65838673856363727632653272a032a0531063b853a7a2b58675b27587656572a372a072b3a072a032a03170a2b5a0b571a5b0a5a073a1723172b052b2a032a072307130))).map Grid.toRows)
private def box30328_17_gram402_run0 : Option (Grid 12) := box30328_17_gram402_run0Rows.map Grid.ofRows
private theorem box30328_17_gram402_run0_eq : (box30328_17_gram400_right.bind (run row30328Orientation.signs 32 0x65838673856363727632653272a032a0531063b853a7a2b58675b27587656572a372a072b3a072a032a03170a2b5a0b571a5b0a5a073a1723172b052b2a032a072307130)) = box30328_17_gram402_run0 := by decide +kernel

private def box30328_17_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram402_run0.bind (run row30328Orientation.signs 2 0x65838673))).map Grid.toRows)
private def box30328_17_gram402_run32 : Option (Grid 12) := box30328_17_gram402_run32Rows.map Grid.ofRows
private theorem box30328_17_gram402_run32_eq : (box30328_17_gram402_run0.bind (run row30328Orientation.signs 2 0x65838673)) = box30328_17_gram402_run32 := by decide +kernel

private theorem box30328_17_gram402_run : box30328_17_gram400_right.bind (run row30328Orientation.signs 34 0x65838673856363727632653272a032a0531063b853a7a2b58675b27587656572a372a072b3a072a032a03170a2b5a0b571a5b0a5a073a1723172b052b2a032a072307130) = box30328_17_gram402_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x65838673856363727632653272a032a0531063b853a7a2b58675b27587656572a372a072b3a072a032a03170a2b5a0b571a5b0a5a073a1723172b052b2a032a072307130 box30328_17_gram402_run0_eq (box30328_17_gram402_run32_eq)

def box30328_17_gram402 : Tree 12 := .close 34 0x65838673856363727632653272a032a0531063b853a7a2b58675b27587656572a372a072b3a072a032a03170a2b5a0b571a5b0a5a073a1723172b052b2a032a072307130
private theorem box30328_17_gram402_checked : box30328_17_gram402.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram400_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram402_run (by decide +kernel)

def box30328_17_gram400 : Tree 12 := .split 90 0xa3b753b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b0733172b052b3a0b2a0a3b7a2b5a0b571a5b073b052a1b0b3a0b2a072a0a3b7a2b5a0b5b073b052b3a0b2a032a0a3b7a2b5a0b5b0a5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b0a5b052b3a0b2a0a0b5b0a5a372b052b2a072a032a07130a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a032a03120a0b5b0a5b0522150 0 7 (126464569001375) box30328_17_gram401 box30328_17_gram402
private theorem box30328_17_gram400_checked : box30328_17_gram400.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram396_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram400_run box30328_17_gram400_left_eq box30328_17_gram400_right_eq box30328_17_gram401_checked box30328_17_gram402_checked

def box30328_17_gram396 : Tree 12 := .split 12 0xb2a6a672a37272a0a0b58073b05265a7b3a787b5b2a5ba75 0 5 (149506922515527) box30328_17_gram397 box30328_17_gram400
private theorem box30328_17_gram396_checked : box30328_17_gram396.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram390_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram396_run box30328_17_gram396_left_eq box30328_17_gram396_right_eq box30328_17_gram397_checked box30328_17_gram400_checked

def box30328_17_gram390 : Tree 12 := .split 3 0x6372327072a0 5 7 (-142641634079700) box30328_17_gram391 box30328_17_gram396
private theorem box30328_17_gram390_checked : box30328_17_gram390.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram389_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram390_run box30328_17_gram390_left_eq box30328_17_gram390_right_eq box30328_17_gram391_checked box30328_17_gram396_checked

private def box30328_17_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram389_right.bind (run row30328Orientation.signs 18 0x6572a07272a0b076a072605272a06572a07272a06372a07272a03270a850a07380737230))).map Grid.toRows)
private def box30328_17_gram403_run0 : Option (Grid 12) := box30328_17_gram403_run0Rows.map Grid.ofRows
private theorem box30328_17_gram403_run0_eq : (box30328_17_gram389_right.bind (run row30328Orientation.signs 18 0x6572a07272a0b076a072605272a06572a07272a06372a07272a03270a850a07380737230)) = box30328_17_gram403_run0 := by decide +kernel

private theorem box30328_17_gram403_run : box30328_17_gram389_right.bind (run row30328Orientation.signs 18 0x6572a07272a0b076a072605272a06572a07272a06372a07272a03270a850a07380737230) = box30328_17_gram403_run0 :=
  box30328_17_gram403_run0_eq

private def box30328_17_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram403_run0 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram403_left : Option (Grid 12) := box30328_17_gram403_leftRows.map Grid.ofRows
private theorem box30328_17_gram403_left_eq : splitChild? row30328Orientation.signs box30328_17_gram403_run0 0 0 5 7 (-142641634079700) false = box30328_17_gram403_left := by decide +kernel

private def box30328_17_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram403_run0 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram403_right : Option (Grid 12) := box30328_17_gram403_rightRows.map Grid.ofRows
private theorem box30328_17_gram403_right_eq : splitChild? row30328Orientation.signs box30328_17_gram403_run0 0 0 5 7 (-142641634079700) true = box30328_17_gram403_right := by decide +kernel

private def box30328_17_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram403_left.bind (run row30328Orientation.signs 18 0x60b880b68073b052605287b086a0b2a0a8b7b2a7a0b5b0a5ba75b075a672657260527250))).map Grid.toRows)
private def box30328_17_gram404_run0 : Option (Grid 12) := box30328_17_gram404_run0Rows.map Grid.ofRows
private theorem box30328_17_gram404_run0_eq : (box30328_17_gram403_left.bind (run row30328Orientation.signs 18 0x60b880b68073b052605287b086a0b2a0a8b7b2a7a0b5b0a5ba75b075a672657260527250)) = box30328_17_gram404_run0 := by decide +kernel

private theorem box30328_17_gram404_run : box30328_17_gram403_left.bind (run row30328Orientation.signs 18 0x60b880b68073b052605287b086a0b2a0a8b7b2a7a0b5b0a5ba75b075a672657260527250) = box30328_17_gram404_run0 :=
  box30328_17_gram404_run0_eq

def box30328_17_gram404 : Tree 12 := .close 18 0x60b880b68073b052605287b086a0b2a0a8b7b2a7a0b5b0a5ba75b075a672657260527250
private theorem box30328_17_gram404_checked : box30328_17_gram404.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram403_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram404_run (by decide +kernel)

private def box30328_17_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram403_right.bind (run row30328Orientation.signs 32 0x60b8b0a7b08780b6b0838073607387637063b0528052605287b0b3a0b2a0637082508730763063b8b2a782b680b6a0b5b0a56572a372b052605286a0b3a0b2a072a032a08230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a032a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba756572a372a07272a03270))).map Grid.toRows)
private def box30328_17_gram405_run0 : Option (Grid 12) := box30328_17_gram405_run0Rows.map Grid.ofRows
private theorem box30328_17_gram405_run0_eq : (box30328_17_gram403_right.bind (run row30328Orientation.signs 32 0x60b8b0a7b08780b6b0838073607387637063b0528052605287b0b3a0b2a0637082508730763063b8b2a782b680b6a0b5b0a56572a372b052605286a0b3a0b2a072a032a08230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a032a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba756572a372a07272a03270)) = box30328_17_gram405_run0 := by decide +kernel

private def box30328_17_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram405_run0.bind (run row30328Orientation.signs 29 0x60b8b0a7b08780b6b0838073607387637063b0528052605287b0b3a0b2a0637082508730763063b8b2a782b680b6a0b5b0a56572a372b0526052))).map Grid.toRows)
private def box30328_17_gram405_run32 : Option (Grid 12) := box30328_17_gram405_run32Rows.map Grid.ofRows
private theorem box30328_17_gram405_run32_eq : (box30328_17_gram405_run0.bind (run row30328Orientation.signs 29 0x60b8b0a7b08780b6b0838073607387637063b0528052605287b0b3a0b2a0637082508730763063b8b2a782b680b6a0b5b0a56572a372b0526052)) = box30328_17_gram405_run32 := by decide +kernel

private theorem box30328_17_gram405_run : box30328_17_gram403_right.bind (run row30328Orientation.signs 61 0x60b8b0a7b08780b6b0838073607387637063b0528052605287b0b3a0b2a0637082508730763063b8b2a782b680b6a0b5b0a56572a372b052605286a0b3a0b2a072a032a08230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a032a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba756572a372a07272a03270) = box30328_17_gram405_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x60b8b0a7b08780b6b0838073607387637063b0528052605287b0b3a0b2a0637082508730763063b8b2a782b680b6a0b5b0a56572a372b052605286a0b3a0b2a072a032a08230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a032a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba756572a372a07272a03270 box30328_17_gram405_run0_eq (box30328_17_gram405_run32_eq)

def box30328_17_gram405 : Tree 12 := .close 61 0x60b8b0a7b08780b6b0838073607387637063b0528052605287b0b3a0b2a0637082508730763063b8b2a782b680b6a0b5b0a56572a372b052605286a0b3a0b2a072a032a08230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a032a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba756572a372a07272a03270
private theorem box30328_17_gram405_checked : box30328_17_gram405.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram403_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram405_run (by decide +kernel)

def box30328_17_gram403 : Tree 12 := .split 18 0x6572a07272a0b076a072605272a06572a07272a06372a07272a03270a850a07380737230 5 7 (-142641634079700) box30328_17_gram404 box30328_17_gram405
private theorem box30328_17_gram403_checked : box30328_17_gram403.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram389_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram403_run box30328_17_gram403_left_eq box30328_17_gram403_right_eq box30328_17_gram404_checked box30328_17_gram405_checked

def box30328_17_gram389 : Tree 12 := .split 1 0xa052 0 7 (137985745758451) box30328_17_gram390 box30328_17_gram403
theorem box30328_17_gram389_checked : box30328_17_gram389.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram371_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram389_run box30328_17_gram389_left_eq box30328_17_gram389_right_eq box30328_17_gram390_checked box30328_17_gram403_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
