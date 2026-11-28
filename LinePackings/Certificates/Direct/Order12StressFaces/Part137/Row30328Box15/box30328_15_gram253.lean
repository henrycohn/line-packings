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
private theorem box30328_15_gram253_run : box30328_15_gram252_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram252_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram252_left

private def box30328_15_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram252_left 0 0 0 7 (91084123580941) false).map Grid.toRows)
private def box30328_15_gram253_left : Option (Grid 12) := box30328_15_gram253_leftRows.map Grid.ofRows
private theorem box30328_15_gram253_left_eq : splitChild? row30328Orientation.signs box30328_15_gram252_left 0 0 0 7 (91084123580941) false = box30328_15_gram253_left := by decide +kernel

private def box30328_15_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram252_left 0 0 0 7 (91084123580941) true).map Grid.toRows)
private def box30328_15_gram253_right : Option (Grid 12) := box30328_15_gram253_rightRows.map Grid.ofRows
private theorem box30328_15_gram253_right_eq : splitChild? row30328Orientation.signs box30328_15_gram252_left 0 0 0 7 (91084123580941) true = box30328_15_gram253_right := by decide +kernel

private theorem box30328_15_gram254_run : box30328_15_gram253_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram253_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram253_left

private def box30328_15_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram253_left 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram254_left : Option (Grid 12) := box30328_15_gram254_leftRows.map Grid.ofRows
private theorem box30328_15_gram254_left_eq : splitChild? row30328Orientation.signs box30328_15_gram253_left 0 0 5 7 (-141590663774112) false = box30328_15_gram254_left := by decide +kernel

private def box30328_15_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram253_left 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram254_right : Option (Grid 12) := box30328_15_gram254_rightRows.map Grid.ofRows
private theorem box30328_15_gram254_right_eq : splitChild? row30328Orientation.signs box30328_15_gram253_left 0 0 5 7 (-141590663774112) true = box30328_15_gram254_right := by decide +kernel

private def box30328_15_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram254_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_15_gram255_run0 : Option (Grid 12) := box30328_15_gram255_run0Rows.map Grid.ofRows
private theorem box30328_15_gram255_run0_eq : (box30328_15_gram254_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_15_gram255_run0 := by decide +kernel

private theorem box30328_15_gram255_run : box30328_15_gram254_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_15_gram255_run0 :=
  box30328_15_gram255_run0_eq

private def box30328_15_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram255_run0 0 0 0 5 (172045596350065) false).map Grid.toRows)
private def box30328_15_gram255_left : Option (Grid 12) := box30328_15_gram255_leftRows.map Grid.ofRows
private theorem box30328_15_gram255_left_eq : splitChild? row30328Orientation.signs box30328_15_gram255_run0 0 0 0 5 (172045596350065) false = box30328_15_gram255_left := by decide +kernel

private def box30328_15_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram255_run0 0 0 0 5 (172045596350065) true).map Grid.toRows)
private def box30328_15_gram255_right : Option (Grid 12) := box30328_15_gram255_rightRows.map Grid.ofRows
private theorem box30328_15_gram255_right_eq : splitChild? row30328Orientation.signs box30328_15_gram255_run0 0 0 0 5 (172045596350065) true = box30328_15_gram255_right := by decide +kernel

private def box30328_15_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram255_left.bind (run row30328Orientation.signs 32 0x53205386327672b56385b265658386536572637272a032a0531063b831b7a2b5b1a586756572a372a072b271a051a1b071b072a032a0b3703170b310a2b572b5b1a5a372a1723172a072b052b271b071a051a1b0327065207120721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150))).map Grid.toRows)
private def box30328_15_gram256_run0 : Option (Grid 12) := box30328_15_gram256_run0Rows.map Grid.ofRows
private theorem box30328_15_gram256_run0_eq : (box30328_15_gram255_left.bind (run row30328Orientation.signs 32 0x53205386327672b56385b265658386536572637272a032a0531063b831b7a2b5b1a586756572a372a072b271a051a1b071b072a032a0b3703170b310a2b572b5b1a5a372a1723172a072b052b271b071a051a1b0327065207120721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150)) = box30328_15_gram256_run0 := by decide +kernel

private def box30328_15_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram256_run0.bind (run row30328Orientation.signs 31 0x53205386327672b56385b265658386536572637272a032a0531063b831b7a2b5b1a586756572a372a072b271a051a1b071b072a032a0b3703170b310a2b5))).map Grid.toRows)
private def box30328_15_gram256_run32 : Option (Grid 12) := box30328_15_gram256_run32Rows.map Grid.ofRows
private theorem box30328_15_gram256_run32_eq : (box30328_15_gram256_run0.bind (run row30328Orientation.signs 31 0x53205386327672b56385b265658386536572637272a032a0531063b831b7a2b5b1a586756572a372a072b271a051a1b071b072a032a0b3703170b310a2b5)) = box30328_15_gram256_run32 := by decide +kernel

private theorem box30328_15_gram256_run : box30328_15_gram255_left.bind (run row30328Orientation.signs 63 0x53205386327672b56385b265658386536572637272a032a0531063b831b7a2b5b1a586756572a372a072b271a051a1b071b072a032a0b3703170b310a2b572b5b1a5a372a1723172a072b052b271b071a051a1b0327065207120721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150) = box30328_15_gram256_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x53205386327672b56385b265658386536572637272a032a0531063b831b7a2b5b1a586756572a372a072b271a051a1b071b072a032a0b3703170b310a2b572b5b1a5a372a1723172a072b052b271b071a051a1b0327065207120721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150 box30328_15_gram256_run0_eq (box30328_15_gram256_run32_eq)

def box30328_15_gram256 : Tree 12 := .close 63 0x53205386327672b56385b265658386536572637272a032a0531063b831b7a2b5b1a586756572a372a072b271a051a1b071b072a032a0b3703170b310a2b572b5b1a5a372a1723172a072b052b271b071a051a1b0327065207120721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150
private theorem box30328_15_gram256_checked : box30328_15_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram255_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram256_run (by decide +kernel)

private def box30328_15_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram255_right.bind (run row30328Orientation.signs 32 0x76535382653232a063b882b6a2b586538253a372a0726532b271a05172a032a0b370b31063b8a2b5b1a5867382738753a372a172a072b052b271b071a051a1b071b072a0b3706370b3105310321063b8a2b5b1a586756572a172a0726072b052b271b071a051a1b071b072a03170b310a2b5b1a5b271b071a051a1b071b03172a072b052b271b071a05171b032706520721072b571a56372a1726072b052b271b0717120721072b571a5b0a5a172b27132707120721072b571a5a1b2b2a12150))).map Grid.toRows)
private def box30328_15_gram257_run0 : Option (Grid 12) := box30328_15_gram257_run0Rows.map Grid.ofRows
private theorem box30328_15_gram257_run0_eq : (box30328_15_gram255_right.bind (run row30328Orientation.signs 32 0x76535382653232a063b882b6a2b586538253a372a0726532b271a05172a032a0b370b31063b8a2b5b1a5867382738753a372a172a072b052b271b071a051a1b071b072a0b3706370b3105310321063b8a2b5b1a586756572a172a0726072b052b271b071a051a1b071b072a03170b310a2b5b1a5b271b071a051a1b071b03172a072b052b271b071a05171b032706520721072b571a56372a1726072b052b271b0717120721072b571a5b0a5a172b27132707120721072b571a5a1b2b2a12150)) = box30328_15_gram257_run0 := by decide +kernel

private def box30328_15_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram257_run0.bind (run row30328Orientation.signs 32 0x76535382653232a063b882b6a2b586538253a372a0726532b271a05172a032a0b370b31063b8a2b5b1a5867382738753a372a172a072b052b271b071a051a1b071b072a0b3706370b3105310321063b8a2b5b1a586756572a172a0726072b052b271b071a051a1b071b072a03170b310a2b5b1a5b271b071a051a1b071b03172))).map Grid.toRows)
private def box30328_15_gram257_run32 : Option (Grid 12) := box30328_15_gram257_run32Rows.map Grid.ofRows
private theorem box30328_15_gram257_run32_eq : (box30328_15_gram257_run0.bind (run row30328Orientation.signs 32 0x76535382653232a063b882b6a2b586538253a372a0726532b271a05172a032a0b370b31063b8a2b5b1a5867382738753a372a172a072b052b271b071a051a1b071b072a0b3706370b3105310321063b8a2b5b1a586756572a172a0726072b052b271b071a051a1b071b072a03170b310a2b5b1a5b271b071a051a1b071b03172)) = box30328_15_gram257_run32 := by decide +kernel

private def box30328_15_gram257_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram257_run32.bind (run row30328Orientation.signs 32 0x76535382653232a063b882b6a2b586538253a372a0726532b271a05172a032a0b370b31063b8a2b5b1a5867382738753a372a172a072b052b271b071a051a1b0))).map Grid.toRows)
private def box30328_15_gram257_run64 : Option (Grid 12) := box30328_15_gram257_run64Rows.map Grid.ofRows
private theorem box30328_15_gram257_run64_eq : (box30328_15_gram257_run32.bind (run row30328Orientation.signs 32 0x76535382653232a063b882b6a2b586538253a372a0726532b271a05172a032a0b370b31063b8a2b5b1a5867382738753a372a172a072b052b271b071a051a1b0)) = box30328_15_gram257_run64 := by decide +kernel

private theorem box30328_15_gram257_run : box30328_15_gram255_right.bind (run row30328Orientation.signs 96 0x76535382653232a063b882b6a2b586538253a372a0726532b271a05172a032a0b370b31063b8a2b5b1a5867382738753a372a172a072b052b271b071a051a1b071b072a0b3706370b3105310321063b8a2b5b1a586756572a172a0726072b052b271b071a051a1b071b072a03170b310a2b5b1a5b271b071a051a1b071b03172a072b052b271b071a05171b032706520721072b571a56372a1726072b052b271b0717120721072b571a5b0a5a172b27132707120721072b571a5a1b2b2a12150) = box30328_15_gram257_run64 :=
  run_from_eq row30328Orientation.signs 32 64 0x76535382653232a063b882b6a2b586538253a372a0726532b271a05172a032a0b370b31063b8a2b5b1a5867382738753a372a172a072b052b271b071a051a1b071b072a0b3706370b3105310321063b8a2b5b1a586756572a172a0726072b052b271b071a051a1b071b072a03170b310a2b5b1a5b271b071a051a1b071b03172a072b052b271b071a05171b032706520721072b571a56372a1726072b052b271b0717120721072b571a5b0a5a172b27132707120721072b571a5a1b2b2a12150 box30328_15_gram257_run0_eq (run_from_eq row30328Orientation.signs 32 32 0x76535382653232a063b882b6a2b586538253a372a0726532b271a05172a032a0b370b31063b8a2b5b1a5867382738753a372a172a072b052b271b071a051a1b071b072a0b3706370b3105310321063b8a2b5b1a586756572a172a0726072b052b271b071a051a1b071b072a03170b310a2b5b1a5b271b071a051a1b071b03172 box30328_15_gram257_run32_eq (box30328_15_gram257_run64_eq))

def box30328_15_gram257 : Tree 12 := .close 96 0x76535382653232a063b882b6a2b586538253a372a0726532b271a05172a032a0b370b31063b8a2b5b1a5867382738753a372a172a072b052b271b071a051a1b071b072a0b3706370b3105310321063b8a2b5b1a586756572a172a0726072b052b271b071a051a1b071b072a03170b310a2b5b1a5b271b071a051a1b071b03172a072b052b271b071a05171b032706520721072b571a56372a1726072b052b271b0717120721072b571a5b0a5a172b27132707120721072b571a5a1b2b2a12150
private theorem box30328_15_gram257_checked : box30328_15_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram255_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram257_run (by decide +kernel)

def box30328_15_gram255 : Tree 12 := .split 2 0xa1b5ba75 0 5 (172045596350065) box30328_15_gram256 box30328_15_gram257
private theorem box30328_15_gram255_checked : box30328_15_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram254_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram255_run box30328_15_gram255_left_eq box30328_15_gram255_right_eq box30328_15_gram256_checked box30328_15_gram257_checked

private def box30328_15_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram254_right.bind (run row30328Orientation.signs 3 0x72a0a0b5ba75))).map Grid.toRows)
private def box30328_15_gram258_run0 : Option (Grid 12) := box30328_15_gram258_run0Rows.map Grid.ofRows
private theorem box30328_15_gram258_run0_eq : (box30328_15_gram254_right.bind (run row30328Orientation.signs 3 0x72a0a0b5ba75)) = box30328_15_gram258_run0 := by decide +kernel

private theorem box30328_15_gram258_run : box30328_15_gram254_right.bind (run row30328Orientation.signs 3 0x72a0a0b5ba75) = box30328_15_gram258_run0 :=
  box30328_15_gram258_run0_eq

private def box30328_15_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram258_run0 0 0 0 5 (172045596350065) false).map Grid.toRows)
private def box30328_15_gram258_left : Option (Grid 12) := box30328_15_gram258_leftRows.map Grid.ofRows
private theorem box30328_15_gram258_left_eq : splitChild? row30328Orientation.signs box30328_15_gram258_run0 0 0 0 5 (172045596350065) false = box30328_15_gram258_left := by decide +kernel

private def box30328_15_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram258_run0 0 0 0 5 (172045596350065) true).map Grid.toRows)
private def box30328_15_gram258_right : Option (Grid 12) := box30328_15_gram258_rightRows.map Grid.ofRows
private theorem box30328_15_gram258_right_eq : splitChild? row30328Orientation.signs box30328_15_gram258_run0 0 0 0 5 (172045596350065) true = box30328_15_gram258_right := by decide +kernel

private def box30328_15_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram258_left.bind (run row30328Orientation.signs 14 0x21707250715072b571a5a172b2717120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_15_gram259_run0 : Option (Grid 12) := box30328_15_gram259_run0Rows.map Grid.ofRows
private theorem box30328_15_gram259_run0_eq : (box30328_15_gram258_left.bind (run row30328Orientation.signs 14 0x21707250715072b571a5a172b2717120721072b571a5a152b2512150)) = box30328_15_gram259_run0 := by decide +kernel

private theorem box30328_15_gram259_run : box30328_15_gram258_left.bind (run row30328Orientation.signs 14 0x21707250715072b571a5a172b2717120721072b571a5a152b2512150) = box30328_15_gram259_run0 :=
  box30328_15_gram259_run0_eq

def box30328_15_gram259 : Tree 12 := .close 14 0x21707250715072b571a5a172b2717120721072b571a5a152b2512150
private theorem box30328_15_gram259_checked : box30328_15_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram258_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram259_run (by decide +kernel)

private def box30328_15_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram258_right.bind (run row30328Orientation.signs 32 0x873232a087608630763063b860b8a3b782b680b6a2b5807386536572a0726072b052b271b071a05171b06370b3105310721063b872b5b1a571a58675a1758765b3a26572a37231726072b052b271b07132707120721072b5b1a571a56372a172b052b27132707120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_15_gram260_run0 : Option (Grid 12) := box30328_15_gram260_run0Rows.map Grid.ofRows
private theorem box30328_15_gram260_run0_eq : (box30328_15_gram258_right.bind (run row30328Orientation.signs 32 0x873232a087608630763063b860b8a3b782b680b6a2b5807386536572a0726072b052b271b071a05171b06370b3105310721063b872b5b1a571a58675a1758765b3a26572a37231726072b052b271b07132707120721072b5b1a571a56372a172b052b27132707120721072b571a5a152b2512150)) = box30328_15_gram260_run0 := by decide +kernel

private def box30328_15_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram260_run0.bind (run row30328Orientation.signs 26 0x873232a087608630763063b860b8a3b782b680b6a2b5807386536572a0726072b052b271b071a05171b06370b3105310721063b8))).map Grid.toRows)
private def box30328_15_gram260_run32 : Option (Grid 12) := box30328_15_gram260_run32Rows.map Grid.ofRows
private theorem box30328_15_gram260_run32_eq : (box30328_15_gram260_run0.bind (run row30328Orientation.signs 26 0x873232a087608630763063b860b8a3b782b680b6a2b5807386536572a0726072b052b271b071a05171b06370b3105310721063b8)) = box30328_15_gram260_run32 := by decide +kernel

private theorem box30328_15_gram260_run : box30328_15_gram258_right.bind (run row30328Orientation.signs 58 0x873232a087608630763063b860b8a3b782b680b6a2b5807386536572a0726072b052b271b071a05171b06370b3105310721063b872b5b1a571a58675a1758765b3a26572a37231726072b052b271b07132707120721072b5b1a571a56372a172b052b27132707120721072b571a5a152b2512150) = box30328_15_gram260_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x873232a087608630763063b860b8a3b782b680b6a2b5807386536572a0726072b052b271b071a05171b06370b3105310721063b872b5b1a571a58675a1758765b3a26572a37231726072b052b271b07132707120721072b5b1a571a56372a172b052b27132707120721072b571a5a152b2512150 box30328_15_gram260_run0_eq (box30328_15_gram260_run32_eq)

def box30328_15_gram260 : Tree 12 := .close 58 0x873232a087608630763063b860b8a3b782b680b6a2b5807386536572a0726072b052b271b071a05171b06370b3105310721063b872b5b1a571a58675a1758765b3a26572a37231726072b052b271b07132707120721072b5b1a571a56372a172b052b27132707120721072b571a5a152b2512150
private theorem box30328_15_gram260_checked : box30328_15_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram258_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram260_run (by decide +kernel)

def box30328_15_gram258 : Tree 12 := .split 3 0x72a0a0b5ba75 0 5 (172045596350065) box30328_15_gram259 box30328_15_gram260
private theorem box30328_15_gram258_checked : box30328_15_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram254_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram258_run box30328_15_gram258_left_eq box30328_15_gram258_right_eq box30328_15_gram259_checked box30328_15_gram260_checked

def box30328_15_gram254 : Tree 12 := .split 0 0x0 5 7 (-141590663774112) box30328_15_gram255 box30328_15_gram258
private theorem box30328_15_gram254_checked : box30328_15_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram253_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram254_run box30328_15_gram254_left_eq box30328_15_gram254_right_eq box30328_15_gram255_checked box30328_15_gram258_checked

private def box30328_15_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram253_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_15_gram261_run0 : Option (Grid 12) := box30328_15_gram261_run0Rows.map Grid.ofRows
private theorem box30328_15_gram261_run0_eq : (box30328_15_gram253_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_15_gram261_run0 := by decide +kernel

private theorem box30328_15_gram261_run : box30328_15_gram253_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_15_gram261_run0 :=
  box30328_15_gram261_run0_eq

private def box30328_15_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram261_run0 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram261_left : Option (Grid 12) := box30328_15_gram261_leftRows.map Grid.ofRows
private theorem box30328_15_gram261_left_eq : splitChild? row30328Orientation.signs box30328_15_gram261_run0 0 0 5 7 (-141590663774112) false = box30328_15_gram261_left := by decide +kernel

private def box30328_15_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram261_run0 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram261_right : Option (Grid 12) := box30328_15_gram261_rightRows.map Grid.ofRows
private theorem box30328_15_gram261_right_eq : splitChild? row30328Orientation.signs box30328_15_gram261_run0 0 0 5 7 (-141590663774112) true = box30328_15_gram261_right := by decide +kernel

private def box30328_15_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram261_left.bind (run row30328Orientation.signs 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_15_gram262_run0 : Option (Grid 12) := box30328_15_gram262_run0Rows.map Grid.ofRows
private theorem box30328_15_gram262_run0_eq : (box30328_15_gram261_left.bind (run row30328Orientation.signs 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75)) = box30328_15_gram262_run0 := by decide +kernel

private theorem box30328_15_gram262_run : box30328_15_gram261_left.bind (run row30328Orientation.signs 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75) = box30328_15_gram262_run0 :=
  box30328_15_gram262_run0_eq

private def box30328_15_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram262_run0 0 0 0 5 (172045596350065) false).map Grid.toRows)
private def box30328_15_gram262_left : Option (Grid 12) := box30328_15_gram262_leftRows.map Grid.ofRows
private theorem box30328_15_gram262_left_eq : splitChild? row30328Orientation.signs box30328_15_gram262_run0 0 0 0 5 (172045596350065) false = box30328_15_gram262_left := by decide +kernel

private def box30328_15_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram262_run0 0 0 0 5 (172045596350065) true).map Grid.toRows)
private def box30328_15_gram262_right : Option (Grid 12) := box30328_15_gram262_rightRows.map Grid.ofRows
private theorem box30328_15_gram262_right_eq : splitChild? row30328Orientation.signs box30328_15_gram262_run0 0 0 0 5 (172045596350065) true = box30328_15_gram262_right := by decide +kernel

private def box30328_15_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram262_left.bind (run row30328Orientation.signs 32 0x7063605263b86587b387865387326532652063b882b686728670873082b68673805263b882b6825386706370823080738753b3105310321031703172607272a032a0a372a051a1b071b072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052a051a1b02150))).map Grid.toRows)
private def box30328_15_gram263_run0 : Option (Grid 12) := box30328_15_gram263_run0Rows.map Grid.ofRows
private theorem box30328_15_gram263_run0_eq : (box30328_15_gram262_left.bind (run row30328Orientation.signs 32 0x7063605263b86587b387865387326532652063b882b686728670873082b68673805263b882b6825386706370823080738753b3105310321031703172607272a032a0a372a051a1b071b072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052a051a1b02150)) = box30328_15_gram263_run0 := by decide +kernel

private def box30328_15_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram263_run0.bind (run row30328Orientation.signs 31 0x7063605263b86587b387865387326532652063b882b686728670873082b68673805263b882b6825386706370823080738753b31053103210317031726072))).map Grid.toRows)
private def box30328_15_gram263_run32 : Option (Grid 12) := box30328_15_gram263_run32Rows.map Grid.ofRows
private theorem box30328_15_gram263_run32_eq : (box30328_15_gram263_run0.bind (run row30328Orientation.signs 31 0x7063605263b86587b387865387326532652063b882b686728670873082b68673805263b882b6825386706370823080738753b31053103210317031726072)) = box30328_15_gram263_run32 := by decide +kernel

private theorem box30328_15_gram263_run : box30328_15_gram262_left.bind (run row30328Orientation.signs 63 0x7063605263b86587b387865387326532652063b882b686728670873082b68673805263b882b6825386706370823080738753b3105310321031703172607272a032a0a372a051a1b071b072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052a051a1b02150) = box30328_15_gram263_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x7063605263b86587b387865387326532652063b882b686728670873082b68673805263b882b6825386706370823080738753b3105310321031703172607272a032a0a372a051a1b071b072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052a051a1b02150 box30328_15_gram263_run0_eq (box30328_15_gram263_run32_eq)

def box30328_15_gram263 : Tree 12 := .close 63 0x7063605263b86587b387865387326532652063b882b686728670873082b68673805263b882b6825386706370823080738753b3105310321031703172607272a032a0a372a051a1b071b072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052a051a1b02150
private theorem box30328_15_gram263_checked : box30328_15_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram262_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram263_run (by decide +kernel)

private def box30328_15_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram262_right.bind (run row30328Orientation.signs 24 0x72b5a0b571a5b0a58073a05187b0a1b0b052a051a1b0b2a08230a0b5b0a58073b052a05187b0a1b0b2a0a0b5b0a52150))).map Grid.toRows)
private def box30328_15_gram264_run0 : Option (Grid 12) := box30328_15_gram264_run0Rows.map Grid.ofRows
private theorem box30328_15_gram264_run0_eq : (box30328_15_gram262_right.bind (run row30328Orientation.signs 24 0x72b5a0b571a5b0a58073a05187b0a1b0b052a051a1b0b2a08230a0b5b0a58073b052a05187b0a1b0b2a0a0b5b0a52150)) = box30328_15_gram264_run0 := by decide +kernel

private theorem box30328_15_gram264_run : box30328_15_gram262_right.bind (run row30328Orientation.signs 24 0x72b5a0b571a5b0a58073a05187b0a1b0b052a051a1b0b2a08230a0b5b0a58073b052a05187b0a1b0b2a0a0b5b0a52150) = box30328_15_gram264_run0 :=
  box30328_15_gram264_run0_eq

private def box30328_15_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram264_run0 0 0 0 7 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram264_left : Option (Grid 12) := box30328_15_gram264_leftRows.map Grid.ofRows
private theorem box30328_15_gram264_left_eq : splitChild? row30328Orientation.signs box30328_15_gram264_run0 0 0 0 7 (102650048262244) false = box30328_15_gram264_left := by decide +kernel

private def box30328_15_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram264_run0 0 0 0 7 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram264_right : Option (Grid 12) := box30328_15_gram264_rightRows.map Grid.ofRows
private theorem box30328_15_gram264_right_eq : splitChild? row30328Orientation.signs box30328_15_gram264_run0 0 0 0 7 (102650048262244) true = box30328_15_gram264_right := by decide +kernel

private def box30328_15_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram264_left.bind (run row30328Orientation.signs 32 0x206565836073865353828532653263b882b6b3a586738753825382a063706520b3105310321063b8a8b7a2b5a0b5b1a5b0a58073a853a3726072b052a05187b0a1b0b2a072a086703170b3105310a2b5b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a032707210))).map Grid.toRows)
private def box30328_15_gram265_run0 : Option (Grid 12) := box30328_15_gram265_run0Rows.map Grid.ofRows
private theorem box30328_15_gram265_run0_eq : (box30328_15_gram264_left.bind (run row30328Orientation.signs 32 0x206565836073865353828532653263b882b6b3a586738753825382a063706520b3105310321063b8a8b7a2b5a0b5b1a5b0a58073a853a3726072b052a05187b0a1b0b2a072a086703170b3105310a2b5b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a032707210)) = box30328_15_gram265_run0 := by decide +kernel

private def box30328_15_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram265_run0.bind (run row30328Orientation.signs 22 0x206565836073865353828532653263b882b6b3a586738753825382a063706520b3105310321063b8a8b7a2b5))).map Grid.toRows)
private def box30328_15_gram265_run32 : Option (Grid 12) := box30328_15_gram265_run32Rows.map Grid.ofRows
private theorem box30328_15_gram265_run32_eq : (box30328_15_gram265_run0.bind (run row30328Orientation.signs 22 0x206565836073865353828532653263b882b6b3a586738753825382a063706520b3105310321063b8a8b7a2b5)) = box30328_15_gram265_run32 := by decide +kernel

private theorem box30328_15_gram265_run : box30328_15_gram264_left.bind (run row30328Orientation.signs 54 0x206565836073865353828532653263b882b6b3a586738753825382a063706520b3105310321063b8a8b7a2b5a0b5b1a5b0a58073a853a3726072b052a05187b0a1b0b2a072a086703170b3105310a2b5b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a032707210) = box30328_15_gram265_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x206565836073865353828532653263b882b6b3a586738753825382a063706520b3105310321063b8a8b7a2b5a0b5b1a5b0a58073a853a3726072b052a05187b0a1b0b2a072a086703170b3105310a2b5b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a032707210 box30328_15_gram265_run0_eq (box30328_15_gram265_run32_eq)

def box30328_15_gram265 : Tree 12 := .close 54 0x206565836073865353828532653263b882b6b3a586738753825382a063706520b3105310321063b8a8b7a2b5a0b5b1a5b0a58073a853a3726072b052a05187b0a1b0b2a072a086703170b3105310a2b5b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a032707210
private theorem box30328_15_gram265_checked : box30328_15_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram264_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram265_run (by decide +kernel)

private def box30328_15_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram264_right.bind (run row30328Orientation.signs 28 0x87508730852082b68073875386538253805265325310321063b882b6825386706370317082306520b3108073875331726072537032707250))).map Grid.toRows)
private def box30328_15_gram266_run0 : Option (Grid 12) := box30328_15_gram266_run0Rows.map Grid.ofRows
private theorem box30328_15_gram266_run0_eq : (box30328_15_gram264_right.bind (run row30328Orientation.signs 28 0x87508730852082b68073875386538253805265325310321063b882b6825386706370317082306520b3108073875331726072537032707250)) = box30328_15_gram266_run0 := by decide +kernel

private theorem box30328_15_gram266_run : box30328_15_gram264_right.bind (run row30328Orientation.signs 28 0x87508730852082b68073875386538253805265325310321063b882b6825386706370317082306520b3108073875331726072537032707250) = box30328_15_gram266_run0 :=
  box30328_15_gram266_run0_eq

def box30328_15_gram266 : Tree 12 := .close 28 0x87508730852082b68073875386538253805265325310321063b882b6825386706370317082306520b3108073875331726072537032707250
private theorem box30328_15_gram266_checked : box30328_15_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram264_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram266_run (by decide +kernel)

def box30328_15_gram264 : Tree 12 := .split 24 0x72b5a0b571a5b0a58073a05187b0a1b0b052a051a1b0b2a08230a0b5b0a58073b052a05187b0a1b0b2a0a0b5b0a52150 0 7 (102650048262244) box30328_15_gram265 box30328_15_gram266
private theorem box30328_15_gram264_checked : box30328_15_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram262_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram264_run box30328_15_gram264_left_eq box30328_15_gram264_right_eq box30328_15_gram265_checked box30328_15_gram266_checked

def box30328_15_gram262 : Tree 12 := .split 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75 0 5 (172045596350065) box30328_15_gram263 box30328_15_gram264
private theorem box30328_15_gram262_checked : box30328_15_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram261_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram262_run box30328_15_gram262_left_eq box30328_15_gram262_right_eq box30328_15_gram263_checked box30328_15_gram264_checked

private def box30328_15_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram261_right.bind (run row30328Orientation.signs 3 0xb3a787b5ba75))).map Grid.toRows)
private def box30328_15_gram267_run0 : Option (Grid 12) := box30328_15_gram267_run0Rows.map Grid.ofRows
private theorem box30328_15_gram267_run0_eq : (box30328_15_gram261_right.bind (run row30328Orientation.signs 3 0xb3a787b5ba75)) = box30328_15_gram267_run0 := by decide +kernel

private theorem box30328_15_gram267_run : box30328_15_gram261_right.bind (run row30328Orientation.signs 3 0xb3a787b5ba75) = box30328_15_gram267_run0 :=
  box30328_15_gram267_run0_eq

private def box30328_15_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram267_run0 0 0 0 5 (172045596350065) false).map Grid.toRows)
private def box30328_15_gram267_left : Option (Grid 12) := box30328_15_gram267_leftRows.map Grid.ofRows
private theorem box30328_15_gram267_left_eq : splitChild? row30328Orientation.signs box30328_15_gram267_run0 0 0 0 5 (172045596350065) false = box30328_15_gram267_left := by decide +kernel

private def box30328_15_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram267_run0 0 0 0 5 (172045596350065) true).map Grid.toRows)
private def box30328_15_gram267_right : Option (Grid 12) := box30328_15_gram267_rightRows.map Grid.ofRows
private theorem box30328_15_gram267_right_eq : splitChild? row30328Orientation.signs box30328_15_gram267_run0 0 0 0 5 (172045596350065) true = box30328_15_gram267_right := by decide +kernel

private def box30328_15_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram267_left.bind (run row30328Orientation.signs 11 0x72b5b210b0a572a0a0b571a5b0a5a152b052b2512150))).map Grid.toRows)
private def box30328_15_gram268_run0 : Option (Grid 12) := box30328_15_gram268_run0Rows.map Grid.ofRows
private theorem box30328_15_gram268_run0_eq : (box30328_15_gram267_left.bind (run row30328Orientation.signs 11 0x72b5b210b0a572a0a0b571a5b0a5a152b052b2512150)) = box30328_15_gram268_run0 := by decide +kernel

private theorem box30328_15_gram268_run : box30328_15_gram267_left.bind (run row30328Orientation.signs 11 0x72b5b210b0a572a0a0b571a5b0a5a152b052b2512150) = box30328_15_gram268_run0 :=
  box30328_15_gram268_run0_eq

private def box30328_15_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram268_run0 0 0 0 7 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram268_left : Option (Grid 12) := box30328_15_gram268_leftRows.map Grid.ofRows
private theorem box30328_15_gram268_left_eq : splitChild? row30328Orientation.signs box30328_15_gram268_run0 0 0 0 7 (102650048262244) false = box30328_15_gram268_left := by decide +kernel

private def box30328_15_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram268_run0 0 0 0 7 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram268_right : Option (Grid 12) := box30328_15_gram268_rightRows.map Grid.ofRows
private theorem box30328_15_gram268_right_eq : splitChild? row30328Orientation.signs box30328_15_gram268_run0 0 0 0 7 (102650048262244) true = box30328_15_gram268_right := by decide +kernel

private def box30328_15_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram268_left.bind (run row30328Orientation.signs 32 0x763063b860b880b68073865365726072b052b271b07171b0b3706370b3105310721063b872b5b1a571a58675a1758765b3a26572a372a17231726072b052b271b071327065207120721072b571a5a1726072b271712072b571a56372a172b27172a032707120))).map Grid.toRows)
private def box30328_15_gram269_run0 : Option (Grid 12) := box30328_15_gram269_run0Rows.map Grid.ofRows
private theorem box30328_15_gram269_run0_eq : (box30328_15_gram268_left.bind (run row30328Orientation.signs 32 0x763063b860b880b68073865365726072b052b271b07171b0b3706370b3105310721063b872b5b1a571a58675a1758765b3a26572a372a17231726072b052b271b071327065207120721072b571a5a1726072b271712072b571a56372a172b27172a032707120)) = box30328_15_gram269_run0 := by decide +kernel

private def box30328_15_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram269_run0.bind (run row30328Orientation.signs 19 0x763063b860b880b68073865365726072b052b271b07171b0b3706370b3105310721063b872b5))).map Grid.toRows)
private def box30328_15_gram269_run32 : Option (Grid 12) := box30328_15_gram269_run32Rows.map Grid.ofRows
private theorem box30328_15_gram269_run32_eq : (box30328_15_gram269_run0.bind (run row30328Orientation.signs 19 0x763063b860b880b68073865365726072b052b271b07171b0b3706370b3105310721063b872b5)) = box30328_15_gram269_run32 := by decide +kernel

private theorem box30328_15_gram269_run : box30328_15_gram268_left.bind (run row30328Orientation.signs 51 0x763063b860b880b68073865365726072b052b271b07171b0b3706370b3105310721063b872b5b1a571a58675a1758765b3a26572a372a17231726072b052b271b071327065207120721072b571a5a1726072b271712072b571a56372a172b27172a032707120) = box30328_15_gram269_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x763063b860b880b68073865365726072b052b271b07171b0b3706370b3105310721063b872b5b1a571a58675a1758765b3a26572a372a17231726072b052b271b071327065207120721072b571a5a1726072b271712072b571a56372a172b27172a032707120 box30328_15_gram269_run0_eq (box30328_15_gram269_run32_eq)

def box30328_15_gram269 : Tree 12 := .close 51 0x763063b860b880b68073865365726072b052b271b07171b0b3706370b3105310721063b872b5b1a571a58675a1758765b3a26572a372a17231726072b052b271b071327065207120721072b571a5a1726072b271712072b571a56372a172b27172a032707120
private theorem box30328_15_gram269_checked : box30328_15_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram268_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram269_run (by decide +kernel)

private def box30328_15_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram268_right.bind (run row30328Orientation.signs 32 0x8053538250828052853282b6807386538253653282a063705310321063b8a8b786758765a8536572a072607272a031706520b310531053a7a2b572b5b1a571a5b275a372a1723172a0726072b052b27172a0327082307130a2b572b5a0b571a5a1723172b05272a032707120b2a772b5a0b571a5a172b052b2a072a071303120b0a7a07380736372b05232707230))).map Grid.toRows)
private def box30328_15_gram270_run0 : Option (Grid 12) := box30328_15_gram270_run0Rows.map Grid.ofRows
private theorem box30328_15_gram270_run0_eq : (box30328_15_gram268_right.bind (run row30328Orientation.signs 32 0x8053538250828052853282b6807386538253653282a063705310321063b8a8b786758765a8536572a072607272a031706520b310531053a7a2b572b5b1a571a5b275a372a1723172a0726072b052b27172a0327082307130a2b572b5a0b571a5a1723172b05272a032707120b2a772b5a0b571a5a172b052b2a072a071303120b0a7a07380736372b05232707230)) = box30328_15_gram270_run0 := by decide +kernel

private def box30328_15_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram270_run0.bind (run row30328Orientation.signs 32 0x8053538250828052853282b6807386538253653282a063705310321063b8a8b786758765a8536572a072607272a031706520b310531053a7a2b572b5b1a571a5b275a372a1723172a0726072b052))).map Grid.toRows)
private def box30328_15_gram270_run32 : Option (Grid 12) := box30328_15_gram270_run32Rows.map Grid.ofRows
private theorem box30328_15_gram270_run32_eq : (box30328_15_gram270_run0.bind (run row30328Orientation.signs 32 0x8053538250828052853282b6807386538253653282a063705310321063b8a8b786758765a8536572a072607272a031706520b310531053a7a2b572b5b1a571a5b275a372a1723172a0726072b052)) = box30328_15_gram270_run32 := by decide +kernel

private def box30328_15_gram270_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram270_run32.bind (run row30328Orientation.signs 7 0x8053538250828052853282b68073))).map Grid.toRows)
private def box30328_15_gram270_run64 : Option (Grid 12) := box30328_15_gram270_run64Rows.map Grid.ofRows
private theorem box30328_15_gram270_run64_eq : (box30328_15_gram270_run32.bind (run row30328Orientation.signs 7 0x8053538250828052853282b68073)) = box30328_15_gram270_run64 := by decide +kernel

private theorem box30328_15_gram270_run : box30328_15_gram268_right.bind (run row30328Orientation.signs 71 0x8053538250828052853282b6807386538253653282a063705310321063b8a8b786758765a8536572a072607272a031706520b310531053a7a2b572b5b1a571a5b275a372a1723172a0726072b052b27172a0327082307130a2b572b5a0b571a5a1723172b05272a032707120b2a772b5a0b571a5a172b052b2a072a071303120b0a7a07380736372b05232707230) = box30328_15_gram270_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x8053538250828052853282b6807386538253653282a063705310321063b8a8b786758765a8536572a072607272a031706520b310531053a7a2b572b5b1a571a5b275a372a1723172a0726072b052b27172a0327082307130a2b572b5a0b571a5a1723172b05272a032707120b2a772b5a0b571a5a172b052b2a072a071303120b0a7a07380736372b05232707230 box30328_15_gram270_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x8053538250828052853282b6807386538253653282a063705310321063b8a8b786758765a8536572a072607272a031706520b310531053a7a2b572b5b1a571a5b275a372a1723172a0726072b052 box30328_15_gram270_run32_eq (box30328_15_gram270_run64_eq))

def box30328_15_gram270 : Tree 12 := .close 71 0x8053538250828052853282b6807386538253653282a063705310321063b8a8b786758765a8536572a072607272a031706520b310531053a7a2b572b5b1a571a5b275a372a1723172a0726072b052b27172a0327082307130a2b572b5a0b571a5a1723172b05272a032707120b2a772b5a0b571a5a172b052b2a072a071303120b0a7a07380736372b05232707230
private theorem box30328_15_gram270_checked : box30328_15_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram268_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram270_run (by decide +kernel)

def box30328_15_gram268 : Tree 12 := .split 11 0x72b5b210b0a572a0a0b571a5b0a5a152b052b2512150 0 7 (102650048262244) box30328_15_gram269 box30328_15_gram270
private theorem box30328_15_gram268_checked : box30328_15_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram267_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram268_run box30328_15_gram268_left_eq box30328_15_gram268_right_eq box30328_15_gram269_checked box30328_15_gram270_checked

private def box30328_15_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram267_right.bind (run row30328Orientation.signs 22 0x72b5a0b571a5a1b0b2a072a0b052b2a0a0b5b0a56372b052b2a0327072b5a0b5b0a5b05272a0a0b5b2512150))).map Grid.toRows)
private def box30328_15_gram271_run0 : Option (Grid 12) := box30328_15_gram271_run0Rows.map Grid.ofRows
private theorem box30328_15_gram271_run0_eq : (box30328_15_gram267_right.bind (run row30328Orientation.signs 22 0x72b5a0b571a5a1b0b2a072a0b052b2a0a0b5b0a56372b052b2a0327072b5a0b5b0a5b05272a0a0b5b2512150)) = box30328_15_gram271_run0 := by decide +kernel

private theorem box30328_15_gram271_run : box30328_15_gram267_right.bind (run row30328Orientation.signs 22 0x72b5a0b571a5a1b0b2a072a0b052b2a0a0b5b0a56372b052b2a0327072b5a0b5b0a5b05272a0a0b5b2512150) = box30328_15_gram271_run0 :=
  box30328_15_gram271_run0_eq

private def box30328_15_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram271_run0 0 0 0 7 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram271_left : Option (Grid 12) := box30328_15_gram271_leftRows.map Grid.ofRows
private theorem box30328_15_gram271_left_eq : splitChild? row30328Orientation.signs box30328_15_gram271_run0 0 0 0 7 (102650048262244) false = box30328_15_gram271_left := by decide +kernel

private def box30328_15_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram271_run0 0 0 0 7 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram271_right : Option (Grid 12) := box30328_15_gram271_rightRows.map Grid.ofRows
private theorem box30328_15_gram271_right_eq : splitChild? row30328Orientation.signs box30328_15_gram271_run0 0 0 0 7 (102650048262244) true = box30328_15_gram271_right := by decide +kernel

private def box30328_15_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram271_left.bind (run row30328Orientation.signs 32 0x763063b8607386536072653272a0b3706370b3105310321063b8a2b58673a0726072b052b271b071a051637031707130b310721063b8b376a2b572b5b1a571a58675b275a17587656572a17231726072b052b271b0716370327065207120721072b5b1a571a5a1726072b27172a07120))).map Grid.toRows)
private def box30328_15_gram272_run0 : Option (Grid 12) := box30328_15_gram272_run0Rows.map Grid.ofRows
private theorem box30328_15_gram272_run0_eq : (box30328_15_gram271_left.bind (run row30328Orientation.signs 32 0x763063b8607386536072653272a0b3706370b3105310321063b8a2b58673a0726072b052b271b071a051637031707130b310721063b8b376a2b572b5b1a571a58675b275a17587656572a17231726072b052b271b0716370327065207120721072b5b1a571a5a1726072b27172a07120)) = box30328_15_gram272_run0 := by decide +kernel

private def box30328_15_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram272_run0.bind (run row30328Orientation.signs 24 0x763063b8607386536072653272a0b3706370b3105310321063b8a2b58673a0726072b052b271b071a051637031707130))).map Grid.toRows)
private def box30328_15_gram272_run32 : Option (Grid 12) := box30328_15_gram272_run32Rows.map Grid.ofRows
private theorem box30328_15_gram272_run32_eq : (box30328_15_gram272_run0.bind (run row30328Orientation.signs 24 0x763063b8607386536072653272a0b3706370b3105310321063b8a2b58673a0726072b052b271b071a051637031707130)) = box30328_15_gram272_run32 := by decide +kernel

private theorem box30328_15_gram272_run : box30328_15_gram271_left.bind (run row30328Orientation.signs 56 0x763063b8607386536072653272a0b3706370b3105310321063b8a2b58673a0726072b052b271b071a051637031707130b310721063b8b376a2b572b5b1a571a58675b275a17587656572a17231726072b052b271b0716370327065207120721072b5b1a571a5a1726072b27172a07120) = box30328_15_gram272_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x763063b8607386536072653272a0b3706370b3105310321063b8a2b58673a0726072b052b271b071a051637031707130b310721063b8b376a2b572b5b1a571a58675b275a17587656572a17231726072b052b271b0716370327065207120721072b5b1a571a5a1726072b27172a07120 box30328_15_gram272_run0_eq (box30328_15_gram272_run32_eq)

def box30328_15_gram272 : Tree 12 := .close 56 0x763063b8607386536072653272a0b3706370b3105310321063b8a2b58673a0726072b052b271b071a051637031707130b310721063b8b376a2b572b5b1a571a58675b275a17587656572a17231726072b052b271b0716370327065207120721072b5b1a571a5a1726072b27172a07120
private theorem box30328_15_gram272_checked : box30328_15_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram271_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram272_run (by decide +kernel)

private def box30328_15_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram271_right.bind (run row30328Orientation.signs 32 0x76535382653232a063b882b686538253a37286708230b3105310321063b8b1a58765867380736572a17272a0637031707130b31063b8b376a2b572b5a0b5b1a571a58675b27587656572a17231726072b052b2a072a032a0a370637071306520312072b5a0b571a5b0a5a0736072b052a1b0b2a03270))).map Grid.toRows)
private def box30328_15_gram273_run0 : Option (Grid 12) := box30328_15_gram273_run0Rows.map Grid.ofRows
private theorem box30328_15_gram273_run0_eq : (box30328_15_gram271_right.bind (run row30328Orientation.signs 32 0x76535382653232a063b882b686538253a37286708230b3105310321063b8b1a58765867380736572a17272a0637031707130b31063b8b376a2b572b5a0b5b1a571a58675b27587656572a17231726072b052b2a072a032a0a370637071306520312072b5a0b571a5b0a5a0736072b052a1b0b2a03270)) = box30328_15_gram273_run0 := by decide +kernel

private def box30328_15_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram273_run0.bind (run row30328Orientation.signs 27 0x76535382653232a063b882b686538253a37286708230b3105310321063b8b1a58765867380736572a17272a0637031707130b31063b8))).map Grid.toRows)
private def box30328_15_gram273_run32 : Option (Grid 12) := box30328_15_gram273_run32Rows.map Grid.ofRows
private theorem box30328_15_gram273_run32_eq : (box30328_15_gram273_run0.bind (run row30328Orientation.signs 27 0x76535382653232a063b882b686538253a37286708230b3105310321063b8b1a58765867380736572a17272a0637031707130b31063b8)) = box30328_15_gram273_run32 := by decide +kernel

private theorem box30328_15_gram273_run : box30328_15_gram271_right.bind (run row30328Orientation.signs 59 0x76535382653232a063b882b686538253a37286708230b3105310321063b8b1a58765867380736572a17272a0637031707130b31063b8b376a2b572b5a0b5b1a571a58675b27587656572a17231726072b052b2a072a032a0a370637071306520312072b5a0b571a5b0a5a0736072b052a1b0b2a03270) = box30328_15_gram273_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x76535382653232a063b882b686538253a37286708230b3105310321063b8b1a58765867380736572a17272a0637031707130b31063b8b376a2b572b5a0b5b1a571a58675b27587656572a17231726072b052b2a072a032a0a370637071306520312072b5a0b571a5b0a5a0736072b052a1b0b2a03270 box30328_15_gram273_run0_eq (box30328_15_gram273_run32_eq)

def box30328_15_gram273 : Tree 12 := .close 59 0x76535382653232a063b882b686538253a37286708230b3105310321063b8b1a58765867380736572a17272a0637031707130b31063b8b376a2b572b5a0b5b1a571a58675b27587656572a17231726072b052b2a072a032a0a370637071306520312072b5a0b571a5b0a5a0736072b052a1b0b2a03270
private theorem box30328_15_gram273_checked : box30328_15_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram271_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram273_run (by decide +kernel)

def box30328_15_gram271 : Tree 12 := .split 22 0x72b5a0b571a5a1b0b2a072a0b052b2a0a0b5b0a56372b052b2a0327072b5a0b5b0a5b05272a0a0b5b2512150 0 7 (102650048262244) box30328_15_gram272 box30328_15_gram273
private theorem box30328_15_gram271_checked : box30328_15_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram267_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram271_run box30328_15_gram271_left_eq box30328_15_gram271_right_eq box30328_15_gram272_checked box30328_15_gram273_checked

def box30328_15_gram267 : Tree 12 := .split 3 0xb3a787b5ba75 0 5 (172045596350065) box30328_15_gram268 box30328_15_gram271
private theorem box30328_15_gram267_checked : box30328_15_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram261_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram267_run box30328_15_gram267_left_eq box30328_15_gram267_right_eq box30328_15_gram268_checked box30328_15_gram271_checked

def box30328_15_gram261 : Tree 12 := .split 1 0xa073 5 7 (-141590663774112) box30328_15_gram262 box30328_15_gram267
private theorem box30328_15_gram261_checked : box30328_15_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram253_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram261_run box30328_15_gram261_left_eq box30328_15_gram261_right_eq box30328_15_gram262_checked box30328_15_gram267_checked

def box30328_15_gram253 : Tree 12 := .split 0 0x0 0 7 (91084123580941) box30328_15_gram254 box30328_15_gram261
theorem box30328_15_gram253_checked : box30328_15_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram252_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram253_run box30328_15_gram253_left_eq box30328_15_gram253_right_eq box30328_15_gram254_checked box30328_15_gram261_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
