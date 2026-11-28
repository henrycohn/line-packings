module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

/-! # Gram checks for row 30328 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_2_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram205_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_2_gram251_run0 : Option (Grid 12) := box30328_2_gram251_run0Rows.map Grid.ofRows
private theorem box30328_2_gram251_run0_eq : (box30328_2_gram205_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_2_gram251_run0 := by decide +kernel

private theorem box30328_2_gram251_run : box30328_2_gram205_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_2_gram251_run0 :=
  box30328_2_gram251_run0_eq

private def box30328_2_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram251_run0 0 0 0 7 (156926711306594) false).map Grid.toRows)
private def box30328_2_gram251_left : Option (Grid 12) := box30328_2_gram251_leftRows.map Grid.ofRows
private theorem box30328_2_gram251_left_eq : splitChild? row30328Orientation.signs box30328_2_gram251_run0 0 0 0 7 (156926711306594) false = box30328_2_gram251_left := by decide +kernel

private def box30328_2_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram251_run0 0 0 0 7 (156926711306594) true).map Grid.toRows)
private def box30328_2_gram251_right : Option (Grid 12) := box30328_2_gram251_rightRows.map Grid.ofRows
private theorem box30328_2_gram251_right_eq : splitChild? row30328Orientation.signs box30328_2_gram251_run0 0 0 0 7 (156926711306594) true = box30328_2_gram251_right := by decide +kernel

private theorem box30328_2_gram252_run : box30328_2_gram251_left.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram251_left :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram251_left

private def box30328_2_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram251_left 0 0 5 7 (-158296614247601) false).map Grid.toRows)
private def box30328_2_gram252_left : Option (Grid 12) := box30328_2_gram252_leftRows.map Grid.ofRows
private theorem box30328_2_gram252_left_eq : splitChild? row30328Orientation.signs box30328_2_gram251_left 0 0 5 7 (-158296614247601) false = box30328_2_gram252_left := by decide +kernel

private def box30328_2_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram251_left 0 0 5 7 (-158296614247601) true).map Grid.toRows)
private def box30328_2_gram252_right : Option (Grid 12) := box30328_2_gram252_rightRows.map Grid.ofRows
private theorem box30328_2_gram252_right_eq : splitChild? row30328Orientation.signs box30328_2_gram251_left 0 0 5 7 (-158296614247601) true = box30328_2_gram252_right := by decide +kernel

private def box30328_2_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram252_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_2_gram253_run0 : Option (Grid 12) := box30328_2_gram253_run0Rows.map Grid.ofRows
private theorem box30328_2_gram253_run0_eq : (box30328_2_gram252_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_2_gram253_run0 := by decide +kernel

private theorem box30328_2_gram253_run : box30328_2_gram252_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_2_gram253_run0 :=
  box30328_2_gram253_run0_eq

def box30328_2_gram253 : Tree 12 := .close 1 0x7150
private theorem box30328_2_gram253_checked : box30328_2_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram252_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram253_run (by decide +kernel)

private def box30328_2_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram252_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_2_gram254_run0 : Option (Grid 12) := box30328_2_gram254_run0Rows.map Grid.ofRows
private theorem box30328_2_gram254_run0_eq : (box30328_2_gram252_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_2_gram254_run0 := by decide +kernel

private theorem box30328_2_gram254_run : box30328_2_gram252_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_2_gram254_run0 :=
  box30328_2_gram254_run0_eq

private def box30328_2_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram254_run0 0 0 0 5 (180634374152753) false).map Grid.toRows)
private def box30328_2_gram254_left : Option (Grid 12) := box30328_2_gram254_leftRows.map Grid.ofRows
private theorem box30328_2_gram254_left_eq : splitChild? row30328Orientation.signs box30328_2_gram254_run0 0 0 0 5 (180634374152753) false = box30328_2_gram254_left := by decide +kernel

private def box30328_2_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram254_run0 0 0 0 5 (180634374152753) true).map Grid.toRows)
private def box30328_2_gram254_right : Option (Grid 12) := box30328_2_gram254_rightRows.map Grid.ofRows
private theorem box30328_2_gram254_right_eq : splitChild? row30328Orientation.signs box30328_2_gram254_run0 0 0 0 5 (180634374152753) true = box30328_2_gram254_right := by decide +kernel

private def box30328_2_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram254_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150))).map Grid.toRows)
private def box30328_2_gram255_run0 : Option (Grid 12) := box30328_2_gram255_run0Rows.map Grid.ofRows
private theorem box30328_2_gram255_run0_eq : (box30328_2_gram254_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150)) = box30328_2_gram255_run0 := by decide +kernel

private theorem box30328_2_gram255_run : box30328_2_gram254_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150) = box30328_2_gram255_run0 :=
  box30328_2_gram255_run0_eq

private def box30328_2_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram255_run0 0 0 0 7 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram255_left : Option (Grid 12) := box30328_2_gram255_leftRows.map Grid.ofRows
private theorem box30328_2_gram255_left_eq : splitChild? row30328Orientation.signs box30328_2_gram255_run0 0 0 0 7 (133219048460435) false = box30328_2_gram255_left := by decide +kernel

private def box30328_2_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram255_run0 0 0 0 7 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram255_right : Option (Grid 12) := box30328_2_gram255_rightRows.map Grid.ofRows
private theorem box30328_2_gram255_right_eq : splitChild? row30328Orientation.signs box30328_2_gram255_run0 0 0 0 7 (133219048460435) true = box30328_2_gram255_right := by decide +kernel

private def box30328_2_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram255_left.bind (run row30328Orientation.signs 3 0x6372327072a0))).map Grid.toRows)
private def box30328_2_gram256_run0 : Option (Grid 12) := box30328_2_gram256_run0Rows.map Grid.ofRows
private theorem box30328_2_gram256_run0_eq : (box30328_2_gram255_left.bind (run row30328Orientation.signs 3 0x6372327072a0)) = box30328_2_gram256_run0 := by decide +kernel

private theorem box30328_2_gram256_run : box30328_2_gram255_left.bind (run row30328Orientation.signs 3 0x6372327072a0) = box30328_2_gram256_run0 :=
  box30328_2_gram256_run0_eq

private def box30328_2_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram256_run0 0 0 5 7 (-135273902871945) false).map Grid.toRows)
private def box30328_2_gram256_left : Option (Grid 12) := box30328_2_gram256_leftRows.map Grid.ofRows
private theorem box30328_2_gram256_left_eq : splitChild? row30328Orientation.signs box30328_2_gram256_run0 0 0 5 7 (-135273902871945) false = box30328_2_gram256_left := by decide +kernel

private def box30328_2_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram256_run0 0 0 5 7 (-135273902871945) true).map Grid.toRows)
private def box30328_2_gram256_right : Option (Grid 12) := box30328_2_gram256_rightRows.map Grid.ofRows
private theorem box30328_2_gram256_right_eq : splitChild? row30328Orientation.signs box30328_2_gram256_run0 0 0 5 7 (-135273902871945) true = box30328_2_gram256_right := by decide +kernel

private def box30328_2_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram256_left.bind (run row30328Orientation.signs 32 0x63b8a37272a032a086708230a8b7a0b580738753b3a2a672a372531032a031707130a37231726072b05271a5a1b0b2a072a032a072b5a0b5a372b052b2a0a0b5b0a5ba75))).map Grid.toRows)
private def box30328_2_gram257_run0 : Option (Grid 12) := box30328_2_gram257_run0Rows.map Grid.ofRows
private theorem box30328_2_gram257_run0_eq : (box30328_2_gram256_left.bind (run row30328Orientation.signs 32 0x63b8a37272a032a086708230a8b7a0b580738753b3a2a672a372531032a031707130a37231726072b05271a5a1b0b2a072a032a072b5a0b5a372b052b2a0a0b5b0a5ba75)) = box30328_2_gram257_run0 := by decide +kernel

private def box30328_2_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram257_run0.bind (run row30328Orientation.signs 2 0x63b8a372))).map Grid.toRows)
private def box30328_2_gram257_run32 : Option (Grid 12) := box30328_2_gram257_run32Rows.map Grid.ofRows
private theorem box30328_2_gram257_run32_eq : (box30328_2_gram257_run0.bind (run row30328Orientation.signs 2 0x63b8a372)) = box30328_2_gram257_run32 := by decide +kernel

private theorem box30328_2_gram257_run : box30328_2_gram256_left.bind (run row30328Orientation.signs 34 0x63b8a37272a032a086708230a8b7a0b580738753b3a2a672a372531032a031707130a37231726072b05271a5a1b0b2a072a032a072b5a0b5a372b052b2a0a0b5b0a5ba75) = box30328_2_gram257_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x63b8a37272a032a086708230a8b7a0b580738753b3a2a672a372531032a031707130a37231726072b05271a5a1b0b2a072a032a072b5a0b5a372b052b2a0a0b5b0a5ba75 box30328_2_gram257_run0_eq (box30328_2_gram257_run32_eq)

private def box30328_2_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram257_run32 0 0 0 5 (168780542729673) false).map Grid.toRows)
private def box30328_2_gram257_left : Option (Grid 12) := box30328_2_gram257_leftRows.map Grid.ofRows
private theorem box30328_2_gram257_left_eq : splitChild? row30328Orientation.signs box30328_2_gram257_run32 0 0 0 5 (168780542729673) false = box30328_2_gram257_left := by decide +kernel

private def box30328_2_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram257_run32 0 0 0 5 (168780542729673) true).map Grid.toRows)
private def box30328_2_gram257_right : Option (Grid 12) := box30328_2_gram257_rightRows.map Grid.ofRows
private theorem box30328_2_gram257_right_eq : splitChild? row30328Orientation.signs box30328_2_gram257_run32 0 0 0 5 (168780542729673) true = box30328_2_gram257_right := by decide +kernel

private def box30328_2_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram257_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565837263865353826372653232a063b882b6a2b5a0b5a372b05286a0b3a0b2a072a032a0a0b58073a8538753a2538253a372b05232a065205310))).map Grid.toRows)
private def box30328_2_gram258_run0 : Option (Grid 12) := box30328_2_gram258_run0Rows.map Grid.ofRows
private theorem box30328_2_gram258_run0_eq : (box30328_2_gram257_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565837263865353826372653232a063b882b6a2b5a0b5a372b05286a0b3a0b2a072a032a0a0b58073a8538753a2538253a372b05232a065205310)) = box30328_2_gram258_run0 := by decide +kernel

private def box30328_2_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram258_run0.bind (run row30328Orientation.signs 2 0x327676b5))).map Grid.toRows)
private def box30328_2_gram258_run32 : Option (Grid 12) := box30328_2_gram258_run32Rows.map Grid.ofRows
private theorem box30328_2_gram258_run32_eq : (box30328_2_gram258_run0.bind (run row30328Orientation.signs 2 0x327676b5)) = box30328_2_gram258_run32 := by decide +kernel

private theorem box30328_2_gram258_run : box30328_2_gram257_left.bind (run row30328Orientation.signs 34 0x327676b572b56385b26565837263865353826372653232a063b882b6a2b5a0b5a372b05286a0b3a0b2a072a032a0a0b58073a8538753a2538253a372b05232a065205310) = box30328_2_gram258_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x327676b572b56385b26565837263865353826372653232a063b882b6a2b5a0b5a372b05286a0b3a0b2a072a032a0a0b58073a8538753a2538253a372b05232a065205310 box30328_2_gram258_run0_eq (box30328_2_gram258_run32_eq)

def box30328_2_gram258 : Tree 12 := .close 34 0x327676b572b56385b26565837263865353826372653232a063b882b6a2b5a0b5a372b05286a0b3a0b2a072a032a0a0b58073a8538753a2538253a372b05232a065205310
private theorem box30328_2_gram258_checked : box30328_2_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram257_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram258_run (by decide +kernel)

private def box30328_2_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram257_right.bind (run row30328Orientation.signs 19 0x60b8807360728762b052805286a0b2a072a082b6a0b5b0a586738073a8538753825363725310))).map Grid.toRows)
private def box30328_2_gram259_run0 : Option (Grid 12) := box30328_2_gram259_run0Rows.map Grid.ofRows
private theorem box30328_2_gram259_run0_eq : (box30328_2_gram257_right.bind (run row30328Orientation.signs 19 0x60b8807360728762b052805286a0b2a072a082b6a0b5b0a586738073a8538753825363725310)) = box30328_2_gram259_run0 := by decide +kernel

private theorem box30328_2_gram259_run : box30328_2_gram257_right.bind (run row30328Orientation.signs 19 0x60b8807360728762b052805286a0b2a072a082b6a0b5b0a586738073a8538753825363725310) = box30328_2_gram259_run0 :=
  box30328_2_gram259_run0_eq

def box30328_2_gram259 : Tree 12 := .close 19 0x60b8807360728762b052805286a0b2a072a082b6a0b5b0a586738073a8538753825363725310
private theorem box30328_2_gram259_checked : box30328_2_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram257_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram259_run (by decide +kernel)

def box30328_2_gram257 : Tree 12 := .split 34 0x63b8a37272a032a086708230a8b7a0b580738753b3a2a672a372531032a031707130a37231726072b05271a5a1b0b2a072a032a072b5a0b5a372b052b2a0a0b5b0a5ba75 0 5 (168780542729673) box30328_2_gram258 box30328_2_gram259
private theorem box30328_2_gram257_checked : box30328_2_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram256_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram257_run box30328_2_gram257_left_eq box30328_2_gram257_right_eq box30328_2_gram258_checked box30328_2_gram259_checked

private def box30328_2_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram256_right.bind (run row30328Orientation.signs 32 0x76535382653232a063b882b68675875382536572a37272a087306520b3105310a2b572b5a0b56073b0528052b271317082508230713063b882b6b1a571a58673b3a2a372a1723172b27172a032a06370713063b8a0b571a5b3a2a372a1723172b0526052b2a072a032a0867071306520a0b571a5b0a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a7b0a787b5a0b571a5b0a5ba75a372))).map Grid.toRows)
private def box30328_2_gram260_run0 : Option (Grid 12) := box30328_2_gram260_run0Rows.map Grid.ofRows
private theorem box30328_2_gram260_run0_eq : (box30328_2_gram256_right.bind (run row30328Orientation.signs 32 0x76535382653232a063b882b68675875382536572a37272a087306520b3105310a2b572b5a0b56073b0528052b271317082508230713063b882b6b1a571a58673b3a2a372a1723172b27172a032a06370713063b8a0b571a5b3a2a372a1723172b0526052b2a072a032a0867071306520a0b571a5b0a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a7b0a787b5a0b571a5b0a5ba75a372)) = box30328_2_gram260_run0 := by decide +kernel

private def box30328_2_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram260_run0.bind (run row30328Orientation.signs 32 0x76535382653232a063b882b68675875382536572a37272a087306520b3105310a2b572b5a0b56073b0528052b271317082508230713063b882b6b1a571a58673b3a2a372a1723172b27172a032a06370713063b8a0b571a5b3a2a372a1723172))).map Grid.toRows)
private def box30328_2_gram260_run32 : Option (Grid 12) := box30328_2_gram260_run32Rows.map Grid.ofRows
private theorem box30328_2_gram260_run32_eq : (box30328_2_gram260_run0.bind (run row30328Orientation.signs 32 0x76535382653232a063b882b68675875382536572a37272a087306520b3105310a2b572b5a0b56073b0528052b271317082508230713063b882b6b1a571a58673b3a2a372a1723172b27172a032a06370713063b8a0b571a5b3a2a372a1723172)) = box30328_2_gram260_run32 := by decide +kernel

private def box30328_2_gram260_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram260_run32.bind (run row30328Orientation.signs 16 0x76535382653232a063b882b68675875382536572a37272a087306520b3105310))).map Grid.toRows)
private def box30328_2_gram260_run64 : Option (Grid 12) := box30328_2_gram260_run64Rows.map Grid.ofRows
private theorem box30328_2_gram260_run64_eq : (box30328_2_gram260_run32.bind (run row30328Orientation.signs 16 0x76535382653232a063b882b68675875382536572a37272a087306520b3105310)) = box30328_2_gram260_run64 := by decide +kernel

private theorem box30328_2_gram260_run : box30328_2_gram256_right.bind (run row30328Orientation.signs 80 0x76535382653232a063b882b68675875382536572a37272a087306520b3105310a2b572b5a0b56073b0528052b271317082508230713063b882b6b1a571a58673b3a2a372a1723172b27172a032a06370713063b8a0b571a5b3a2a372a1723172b0526052b2a072a032a0867071306520a0b571a5b0a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a7b0a787b5a0b571a5b0a5ba75a372) = box30328_2_gram260_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0x76535382653232a063b882b68675875382536572a37272a087306520b3105310a2b572b5a0b56073b0528052b271317082508230713063b882b6b1a571a58673b3a2a372a1723172b27172a032a06370713063b8a0b571a5b3a2a372a1723172b0526052b2a072a032a0867071306520a0b571a5b0a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a7b0a787b5a0b571a5b0a5ba75a372 box30328_2_gram260_run0_eq (run_from_eq row30328Orientation.signs 32 16 0x76535382653232a063b882b68675875382536572a37272a087306520b3105310a2b572b5a0b56073b0528052b271317082508230713063b882b6b1a571a58673b3a2a372a1723172b27172a032a06370713063b8a0b571a5b3a2a372a1723172 box30328_2_gram260_run32_eq (box30328_2_gram260_run64_eq))

def box30328_2_gram260 : Tree 12 := .close 80 0x76535382653232a063b882b68675875382536572a37272a087306520b3105310a2b572b5a0b56073b0528052b271317082508230713063b882b6b1a571a58673b3a2a372a1723172b27172a032a06370713063b8a0b571a5b3a2a372a1723172b0526052b2a072a032a0867071306520a0b571a5b0a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a7b0a787b5a0b571a5b0a5ba75a372
private theorem box30328_2_gram260_checked : box30328_2_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram256_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram260_run (by decide +kernel)

def box30328_2_gram256 : Tree 12 := .split 3 0x6372327072a0 5 7 (-135273902871945) box30328_2_gram257 box30328_2_gram260
private theorem box30328_2_gram256_checked : box30328_2_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram255_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram256_run box30328_2_gram256_left_eq box30328_2_gram256_right_eq box30328_2_gram257_checked box30328_2_gram260_checked

private def box30328_2_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram255_right.bind (run row30328Orientation.signs 32 0x70636052653253a032a0652063b865836073a05186a0a83063b8a853a6726572a3726372a1726072b3528052b27186a053a072a032a0a83082b6a8538253a672a372b271a05186a053a072a032a0a830a853a672a372a1726072a05153a072a032a0a372a172a05172a032a0823071a5a172a05172a032a07130531071a5a1723172a05132a0713071a5a372a172317272a0713071a531a2a372a172a07272a032a0713031a2a372a07272a0a1207120a0738073327072507230))).map Grid.toRows)
private def box30328_2_gram261_run0 : Option (Grid 12) := box30328_2_gram261_run0Rows.map Grid.ofRows
private theorem box30328_2_gram261_run0_eq : (box30328_2_gram255_right.bind (run row30328Orientation.signs 32 0x70636052653253a032a0652063b865836073a05186a0a83063b8a853a6726572a3726372a1726072b3528052b27186a053a072a032a0a83082b6a8538253a672a372b271a05186a053a072a032a0a830a853a672a372a1726072a05153a072a032a0a372a172a05172a032a0823071a5a172a05172a032a07130531071a5a1723172a05132a0713071a5a372a172317272a0713071a531a2a372a172a07272a032a0713031a2a372a07272a0a1207120a0738073327072507230)) = box30328_2_gram261_run0 := by decide +kernel

private def box30328_2_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram261_run0.bind (run row30328Orientation.signs 32 0x70636052653253a032a0652063b865836073a05186a0a83063b8a853a6726572a3726372a1726072b3528052b27186a053a072a032a0a83082b6a8538253a672a372b271a05186a053a072a032a0a830a853a672a372a1726072a05153a072a032a0a372a172a05172a032a0823071a5a172a05172a032a07130))).map Grid.toRows)
private def box30328_2_gram261_run32 : Option (Grid 12) := box30328_2_gram261_run32Rows.map Grid.ofRows
private theorem box30328_2_gram261_run32_eq : (box30328_2_gram261_run0.bind (run row30328Orientation.signs 32 0x70636052653253a032a0652063b865836073a05186a0a83063b8a853a6726572a3726372a1726072b3528052b27186a053a072a032a0a83082b6a8538253a672a372b271a05186a053a072a032a0a830a853a672a372a1726072a05153a072a032a0a372a172a05172a032a0823071a5a172a05172a032a07130)) = box30328_2_gram261_run32 := by decide +kernel

private def box30328_2_gram261_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram261_run32.bind (run row30328Orientation.signs 29 0x70636052653253a032a0652063b865836073a05186a0a83063b8a853a6726572a3726372a1726072b3528052b27186a053a072a032a0a83082b6))).map Grid.toRows)
private def box30328_2_gram261_run64 : Option (Grid 12) := box30328_2_gram261_run64Rows.map Grid.ofRows
private theorem box30328_2_gram261_run64_eq : (box30328_2_gram261_run32.bind (run row30328Orientation.signs 29 0x70636052653253a032a0652063b865836073a05186a0a83063b8a853a6726572a3726372a1726072b3528052b27186a053a072a032a0a83082b6)) = box30328_2_gram261_run64 := by decide +kernel

private theorem box30328_2_gram261_run : box30328_2_gram255_right.bind (run row30328Orientation.signs 93 0x70636052653253a032a0652063b865836073a05186a0a83063b8a853a6726572a3726372a1726072b3528052b27186a053a072a032a0a83082b6a8538253a672a372b271a05186a053a072a032a0a830a853a672a372a1726072a05153a072a032a0a372a172a05172a032a0823071a5a172a05172a032a07130531071a5a1723172a05132a0713071a5a372a172317272a0713071a531a2a372a172a07272a032a0713031a2a372a07272a0a1207120a0738073327072507230) = box30328_2_gram261_run64 :=
  run_from_eq row30328Orientation.signs 32 61 0x70636052653253a032a0652063b865836073a05186a0a83063b8a853a6726572a3726372a1726072b3528052b27186a053a072a032a0a83082b6a8538253a672a372b271a05186a053a072a032a0a830a853a672a372a1726072a05153a072a032a0a372a172a05172a032a0823071a5a172a05172a032a07130531071a5a1723172a05132a0713071a5a372a172317272a0713071a531a2a372a172a07272a032a0713031a2a372a07272a0a1207120a0738073327072507230 box30328_2_gram261_run0_eq (run_from_eq row30328Orientation.signs 32 29 0x70636052653253a032a0652063b865836073a05186a0a83063b8a853a6726572a3726372a1726072b3528052b27186a053a072a032a0a83082b6a8538253a672a372b271a05186a053a072a032a0a830a853a672a372a1726072a05153a072a032a0a372a172a05172a032a0823071a5a172a05172a032a07130 box30328_2_gram261_run32_eq (box30328_2_gram261_run64_eq))

def box30328_2_gram261 : Tree 12 := .close 93 0x70636052653253a032a0652063b865836073a05186a0a83063b8a853a6726572a3726372a1726072b3528052b27186a053a072a032a0a83082b6a8538253a672a372b271a05186a053a072a032a0a830a853a672a372a1726072a05153a072a032a0a372a172a05172a032a0823071a5a172a05172a032a07130531071a5a1723172a05132a0713071a5a372a172317272a0713071a531a2a372a172a07272a032a0713031a2a372a07272a0a1207120a0738073327072507230
private theorem box30328_2_gram261_checked : box30328_2_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram255_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram261_run (by decide +kernel)

def box30328_2_gram255 : Tree 12 := .split 4 0xa152b052b2512150 0 7 (133219048460435) box30328_2_gram256 box30328_2_gram261
private theorem box30328_2_gram255_checked : box30328_2_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram254_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram255_run box30328_2_gram255_left_eq box30328_2_gram255_right_eq box30328_2_gram256_checked box30328_2_gram261_checked

private def box30328_2_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram254_right.bind (run row30328Orientation.signs 4 0x71a5a152a0522150))).map Grid.toRows)
private def box30328_2_gram262_run0 : Option (Grid 12) := box30328_2_gram262_run0Rows.map Grid.ofRows
private theorem box30328_2_gram262_run0_eq : (box30328_2_gram254_right.bind (run row30328Orientation.signs 4 0x71a5a152a0522150)) = box30328_2_gram262_run0 := by decide +kernel

private theorem box30328_2_gram262_run : box30328_2_gram254_right.bind (run row30328Orientation.signs 4 0x71a5a152a0522150) = box30328_2_gram262_run0 :=
  box30328_2_gram262_run0_eq

private def box30328_2_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram262_run0 0 0 0 7 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram262_left : Option (Grid 12) := box30328_2_gram262_leftRows.map Grid.ofRows
private theorem box30328_2_gram262_left_eq : splitChild? row30328Orientation.signs box30328_2_gram262_run0 0 0 0 7 (133219048460435) false = box30328_2_gram262_left := by decide +kernel

private def box30328_2_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram262_run0 0 0 0 7 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram262_right : Option (Grid 12) := box30328_2_gram262_rightRows.map Grid.ofRows
private theorem box30328_2_gram262_right_eq : splitChild? row30328Orientation.signs box30328_2_gram262_run0 0 0 0 7 (133219048460435) true = box30328_2_gram262_right := by decide +kernel

private def box30328_2_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram262_left.bind (run row30328Orientation.signs 32 0x5310317071303172607272a032a0a0b5b0a5a372b052b27171a5a17272a032a07130a0b571a5b0a5a372a1723172b052b27132a0713071a531a2a372a17232a0713031a2a37272a032a0a370))).map Grid.toRows)
private def box30328_2_gram263_run0 : Option (Grid 12) := box30328_2_gram263_run0Rows.map Grid.ofRows
private theorem box30328_2_gram263_run0_eq : (box30328_2_gram262_left.bind (run row30328Orientation.signs 32 0x5310317071303172607272a032a0a0b5b0a5a372b052b27171a5a17272a032a07130a0b571a5b0a5a372a1723172b052b27132a0713071a531a2a372a17232a0713031a2a37272a032a0a370)) = box30328_2_gram263_run0 := by decide +kernel

private def box30328_2_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram263_run0.bind (run row30328Orientation.signs 6 0x5310317071303172607272a0))).map Grid.toRows)
private def box30328_2_gram263_run32 : Option (Grid 12) := box30328_2_gram263_run32Rows.map Grid.ofRows
private theorem box30328_2_gram263_run32_eq : (box30328_2_gram263_run0.bind (run row30328Orientation.signs 6 0x5310317071303172607272a0)) = box30328_2_gram263_run32 := by decide +kernel

private theorem box30328_2_gram263_run : box30328_2_gram262_left.bind (run row30328Orientation.signs 38 0x5310317071303172607272a032a0a0b5b0a5a372b052b27171a5a17272a032a07130a0b571a5b0a5a372a1723172b052b27132a0713071a531a2a372a17232a0713031a2a37272a032a0a370) = box30328_2_gram263_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x5310317071303172607272a032a0a0b5b0a5a372b052b27171a5a17272a032a07130a0b571a5b0a5a372a1723172b052b27132a0713071a531a2a372a17232a0713031a2a37272a032a0a370 box30328_2_gram263_run0_eq (box30328_2_gram263_run32_eq)

private def box30328_2_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram263_run32 0 0 5 7 (-135273902871945) false).map Grid.toRows)
private def box30328_2_gram263_left : Option (Grid 12) := box30328_2_gram263_leftRows.map Grid.ofRows
private theorem box30328_2_gram263_left_eq : splitChild? row30328Orientation.signs box30328_2_gram263_run32 0 0 5 7 (-135273902871945) false = box30328_2_gram263_left := by decide +kernel

private def box30328_2_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram263_run32 0 0 5 7 (-135273902871945) true).map Grid.toRows)
private def box30328_2_gram263_right : Option (Grid 12) := box30328_2_gram263_rightRows.map Grid.ofRows
private theorem box30328_2_gram263_right_eq : splitChild? row30328Orientation.signs box30328_2_gram263_run32 0 0 5 7 (-135273902871945) true = box30328_2_gram263_right := by decide +kernel

private def box30328_2_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram263_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_2_gram264_run0 : Option (Grid 12) := box30328_2_gram264_run0Rows.map Grid.ofRows
private theorem box30328_2_gram264_run0_eq : (box30328_2_gram263_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_2_gram264_run0 := by decide +kernel

private theorem box30328_2_gram264_run : box30328_2_gram263_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_2_gram264_run0 :=
  box30328_2_gram264_run0_eq

def box30328_2_gram264 : Tree 12 := .close 1 0x7150
private theorem box30328_2_gram264_checked : box30328_2_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram263_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram264_run (by decide +kernel)

private def box30328_2_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram263_right.bind (run row30328Orientation.signs 32 0x765353828532653232a0531063b882b6a2b586738253b3a2a372637287b0b2a082a072a032a03170823063b8a8b7b3a7a2b572b5a0b571a5b0a5ba7586758073a8538753b3526520))).map Grid.toRows)
private def box30328_2_gram265_run0 : Option (Grid 12) := box30328_2_gram265_run0Rows.map Grid.ofRows
private theorem box30328_2_gram265_run0_eq : (box30328_2_gram263_right.bind (run row30328Orientation.signs 32 0x765353828532653232a0531063b882b6a2b586738253b3a2a372637287b0b2a082a072a032a03170823063b8a8b7b3a7a2b572b5a0b571a5b0a5ba7586758073a8538753b3526520)) = box30328_2_gram265_run0 := by decide +kernel

private def box30328_2_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram265_run0.bind (run row30328Orientation.signs 4 0x7653538285326532))).map Grid.toRows)
private def box30328_2_gram265_run32 : Option (Grid 12) := box30328_2_gram265_run32Rows.map Grid.ofRows
private theorem box30328_2_gram265_run32_eq : (box30328_2_gram265_run0.bind (run row30328Orientation.signs 4 0x7653538285326532)) = box30328_2_gram265_run32 := by decide +kernel

private theorem box30328_2_gram265_run : box30328_2_gram263_right.bind (run row30328Orientation.signs 36 0x765353828532653232a0531063b882b6a2b586738253b3a2a372637287b0b2a082a072a032a03170823063b8a8b7b3a7a2b572b5a0b571a5b0a5ba7586758073a8538753b3526520) = box30328_2_gram265_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x765353828532653232a0531063b882b6a2b586738253b3a2a372637287b0b2a082a072a032a03170823063b8a8b7b3a7a2b572b5a0b571a5b0a5ba7586758073a8538753b3526520 box30328_2_gram265_run0_eq (box30328_2_gram265_run32_eq)

def box30328_2_gram265 : Tree 12 := .close 36 0x765353828532653232a0531063b882b6a2b586738253b3a2a372637287b0b2a082a072a032a03170823063b8a8b7b3a7a2b572b5a0b571a5b0a5ba7586758073a8538753b3526520
private theorem box30328_2_gram265_checked : box30328_2_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram263_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram265_run (by decide +kernel)

def box30328_2_gram263 : Tree 12 := .split 38 0x5310317071303172607272a032a0a0b5b0a5a372b052b27171a5a17272a032a07130a0b571a5b0a5a372a1723172b052b27132a0713071a531a2a372a17232a0713031a2a37272a032a0a370 5 7 (-135273902871945) box30328_2_gram264 box30328_2_gram265
private theorem box30328_2_gram263_checked : box30328_2_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram262_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram263_run box30328_2_gram263_left_eq box30328_2_gram263_right_eq box30328_2_gram264_checked box30328_2_gram265_checked

private def box30328_2_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram262_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_2_gram266_run0 : Option (Grid 12) := box30328_2_gram266_run0Rows.map Grid.ofRows
private theorem box30328_2_gram266_run0_eq : (box30328_2_gram262_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_2_gram266_run0 := by decide +kernel

private theorem box30328_2_gram266_run : box30328_2_gram262_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_2_gram266_run0 :=
  box30328_2_gram266_run0_eq

def box30328_2_gram266 : Tree 12 := .close 1 0x7150
private theorem box30328_2_gram266_checked : box30328_2_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram262_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram266_run (by decide +kernel)

def box30328_2_gram262 : Tree 12 := .split 4 0x71a5a152a0522150 0 7 (133219048460435) box30328_2_gram263 box30328_2_gram266
private theorem box30328_2_gram262_checked : box30328_2_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram254_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram262_run box30328_2_gram262_left_eq box30328_2_gram262_right_eq box30328_2_gram263_checked box30328_2_gram266_checked

def box30328_2_gram254 : Tree 12 := .split 1 0xba75 0 5 (180634374152753) box30328_2_gram255 box30328_2_gram262
private theorem box30328_2_gram254_checked : box30328_2_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram252_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram254_run box30328_2_gram254_left_eq box30328_2_gram254_right_eq box30328_2_gram255_checked box30328_2_gram262_checked

def box30328_2_gram252 : Tree 12 := .split 0 0x0 5 7 (-158296614247601) box30328_2_gram253 box30328_2_gram254
private theorem box30328_2_gram252_checked : box30328_2_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram251_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram252_run box30328_2_gram252_left_eq box30328_2_gram252_right_eq box30328_2_gram253_checked box30328_2_gram254_checked

private def box30328_2_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram251_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_2_gram267_run0 : Option (Grid 12) := box30328_2_gram267_run0Rows.map Grid.ofRows
private theorem box30328_2_gram267_run0_eq : (box30328_2_gram251_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_2_gram267_run0 := by decide +kernel

private theorem box30328_2_gram267_run : box30328_2_gram251_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_2_gram267_run0 :=
  box30328_2_gram267_run0_eq

def box30328_2_gram267 : Tree 12 := .close 1 0x7150
private theorem box30328_2_gram267_checked : box30328_2_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram251_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram267_run (by decide +kernel)

def box30328_2_gram251 : Tree 12 := .split 1 0xa052 0 7 (156926711306594) box30328_2_gram252 box30328_2_gram267
theorem box30328_2_gram251_checked : box30328_2_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram205_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram251_run box30328_2_gram251_left_eq box30328_2_gram251_right_eq box30328_2_gram252_checked box30328_2_gram267_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
